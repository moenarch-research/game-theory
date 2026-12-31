/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.FixedPoint.Brouwer
public import GameTheory.Simplex

/-!
# Nash's theorem

A game with finitely many players, each with a finite nonempty set of strategies and with real
payoffs, has an equilibrium in mixed strategies.

* `Game.exists_isNash_mixed`: Nash's theorem.
* `Game.IsSymmetric`: the players can be exchanged.
* `Game.IsSymmetric.exists_isNash_mixed`: a symmetric game has an equilibrium in which all players
  use the same mixed strategy.
* `exists_forall_le_average`: the common core of both. Let the value of each pure strategy depend
  continuously on a point of a product of simplices. Then there is a point at which no pure strategy
  is worth more than the average.

The proof is that of Nash (1951). From a profile `p` one gets a new one by giving more weight to
each pure strategy that is better than the average, in proportion to its advantage. By Brouwer's
theorem this map has a fixed point. Among the strategies that a player uses there is one that is not
better than the average. Its weight is not increased, and at a fixed point it is not decreased
either, so no strategy has an advantage.

The proof is not constructive: it does not compute an equilibrium.

Nash (1951, Theorem 2) proves more about symmetry: every finite game has an equilibrium that is
invariant under all symmetries of the game, and a symmetry may also rename strategies. Here all
players have the same set of strategies, and only the players are exchanged. Symmetries that rename
strategies are not covered.

## References

* J. F. Nash, *Equilibrium points in n-person games*, Proceedings of the National Academy of
  Sciences 36 (1950)
* J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54 (1951)
* N. Ham, *Notions of anonymity, fairness and symmetry for finite strategic-form games*,
  arXiv:1311.4766
-/

@[expose] public section

namespace GameTheory

open Function Convexity

section Improve

variable {A : Type*} [Fintype A]

/-- How much more than the average the strategy `a` is worth, if the strategies have the values `u`
and are used with the weights `p`. It is zero if `a` is not better than the average. -/
private noncomputable def gain (p u : A → ℝ) (a : A) : ℝ := max 0 (u a - ∑ b, p b * u b)

private theorem gain_nonneg (p u : A → ℝ) (a : A) : 0 ≤ gain p u a := le_max_left _ _

private theorem one_add_sum_gain_pos (p u : A → ℝ) : 0 < 1 + ∑ a, gain p u a :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun a _ => gain_nonneg p u a)

/-- The map of Nash for one player: better strategies get more weight. -/
private noncomputable def improve (p u : A → ℝ) (a : A) : ℝ :=
  (p a + gain p u a) / (1 + ∑ b, gain p u b)

private theorem improve_mem {p : A → ℝ} (hp : p ∈ simplex A) (u : A → ℝ) :
    improve p u ∈ simplex A := by
  refine ⟨fun a => div_nonneg (add_nonneg (hp.1 a) (gain_nonneg p u a))
    (one_add_sum_gain_pos p u).le, ?_⟩
  simp only [improve, ← Finset.sum_div, Finset.sum_add_distrib, hp.2]
  exact div_self (one_add_sum_gain_pos p u).ne'

/-- Some strategy that is used is not better than the average. -/
private theorem exists_le_average {p : A → ℝ} (hp : p ∈ simplex A) (u : A → ℝ) :
    ∃ a, 0 < p a ∧ u a ≤ ∑ b, p b * u b := by
  by_contra! h
  have hsum : ∑ a, p a * (u a - ∑ b, p b * u b) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, sub_self]
  have hterm (a : A) : 0 ≤ p a * (u a - ∑ b, p b * u b) := by
    rcases (hp.1 a).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_nonneg h0.le (sub_nonneg.mpr (h a h0).le)
  have hzero (a : A) : p a = 0 := by
    by_contra hne
    have hpos := (hp.1 a).lt_of_ne' hne
    exact (mul_pos hpos (sub_pos.mpr (h a hpos))).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm a).mp hsum a (Finset.mem_univ a))
  exact one_ne_zero (hp.2.symm.trans (Finset.sum_eq_zero fun a _ => hzero a))

private theorem le_average_of_improve_eq {p : A → ℝ} (hp : p ∈ simplex A) {u : A → ℝ}
    (h : improve p u = p) (a : A) : u a ≤ ∑ b, p b * u b := by
  obtain ⟨c, hc, hle⟩ := exists_le_average hp u
  have hgain : gain p u c = 0 := max_eq_left (sub_nonpos.mpr hle)
  have hfix := congrFun h c
  rw [improve, hgain, add_zero, div_eq_iff (one_add_sum_gain_pos p u).ne', mul_add, mul_one,
    left_eq_add, mul_eq_zero, or_iff_right hc.ne'] at hfix
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => gain_nonneg p u a).mp hfix a
    (Finset.mem_univ a)
  exact sub_nonpos.mp (max_eq_left_iff.mp this)

end Improve

/-- Let `u i p a` be the value of the pure strategy `a` of player `i`, if `p` is the profile of
weights. If it is continuous in `p`, then there is a profile at which no pure strategy is worth more
than the average for the player. -/
theorem exists_forall_le_average {N : Type*} [Finite N] {S : N → Type*} [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] (u : ∀ i, (∀ j, S j → ℝ) → S i → ℝ)
    (hu : ∀ i a, ContinuousOn (fun p => u i p a) (Set.univ.pi fun j => simplex (S j))) :
    ∃ p, (∀ i, p i ∈ simplex (S i)) ∧ ∀ i a, u i p a ≤ ∑ b, p i b * u i p b := by
  have := Fintype.ofFinite N
  have hp (i : N) (a : S i) : Continuous fun p : ∀ j, S j → ℝ => p i a := by fun_prop
  have hgain (i : N) (a : S i) : ContinuousOn (fun p => gain (p i) (u i p) a)
      (Set.univ.pi fun j => simplex (S j)) :=
    (continuous_const.max continuous_id).comp_continuousOn ((hu i a).sub
      (continuousOn_finsetSum _ fun b _ => (hp i b).continuousOn.mul (hu i b)))
  have hcont : ContinuousOn (fun p i => improve (p i) (u i p))
      (Set.univ.pi fun j => simplex (S j)) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun a =>
      ((hp i a).continuousOn.add (hgain i a)).div
        (continuousOn_const.add (continuousOn_finsetSum _ fun b _ => hgain i b))
        fun p _ => (one_add_sum_gain_pos _ _).ne'
  obtain ⟨p, hp, hfix⟩ := FixedPoint.exists_fixedPoint
    (Set.univ_pi_nonempty_iff.mpr fun i => simplex_nonempty)
    (isCompact_univ_pi fun i => isCompact_simplex) (convex_pi fun i _ => convex_simplex) hcont
    fun p hp i hi => improve_mem (hp i hi) _
  exact ⟨p, fun i => hp i trivial,
    fun i => le_average_of_improve_eq (hp i trivial) (congrFun hfix i)⟩

namespace Game

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The payoff of player `i` for the pure strategy `a`, if the others use the weights `p`. -/
private def pureValue {S : N → Type*} [∀ i, Fintype (S i)] (G : Game N S ℝ) (i : N)
    (p : ∀ j, S j → ℝ) (a : S i) : ℝ :=
  ∑ s : ∀ j, S j, (∏ j, p j (s j)) * G.payoff i (update s i a)

private theorem payoff_mixed_eq_pureValue {S : N → Type*} [∀ i, Fintype (S i)] {G : Game N S ℝ}
    (σ : ∀ i, StdSimplex ℝ (S i)) (i : N) (a : S i) :
    G.mixed.payoff i (update σ i (.single a)) = G.pureValue i (fun j => (σ j).weights) a := by
  rw [payoff_mixed, expected_update_single]; rfl

private theorem continuous_pureValue {S : N → Type*} [∀ i, Fintype (S i)] (G : Game N S ℝ) (i : N)
    (a : S i) : Continuous fun p => G.pureValue i p a := by
  unfold pureValue; fun_prop

/-- **Nash's theorem.** A game with finitely many players, each with finitely many strategies and at
least one, and with real payoffs has an equilibrium in mixed strategies. -/
theorem exists_isNash_mixed {S : N → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : Game N S ℝ) : ∃ σ, G.mixed.IsNash σ := by
  obtain ⟨p, hp, h⟩ := exists_forall_le_average G.pureValue
    fun i a => (G.continuous_pureValue i a).continuousOn
  refine ⟨fun i => ofSimplex (p i) (hp i), isNash_mixed_iff.mpr fun i a => ?_⟩
  conv_rhs => rw [← update_eq_self i fun i => ofSimplex (p i) (hp i), payoff_mixed_update]
  simp only [payoff_mixed_eq_pureValue]
  exact h i a

section Symmetric

variable {A : Type*} {R : Type*}

/-- A game in which all players have the same strategies is symmetric if the payoff does not depend
on who is who. In `s ∘ π` player `i` does what player `π i` does in `s`, so `i` gets there what
`π i` gets in `s`. For two players this says that `G.payoff 1 s` is the payoff of player `0` after
the two have exchanged their strategies.

The condition `G.payoff i s = G.payoff (π i) (s ∘ π)` looks similar and is found in the literature,
but it is a different one. For three or more players it also forces all players to have the same
payoff (Ham, Theorem 3.21). -/
def IsSymmetric (G : Game N (fun _ => A) R) : Prop :=
  ∀ (π : Equiv.Perm N) (i : N) (s : N → A), G.payoff (π i) s = G.payoff i (s ∘ π)

/-- The mixed extension of a symmetric game is symmetric. -/
theorem IsSymmetric.mixed [Fintype A] [Field R] [LinearOrder R]
    {G : Game N (fun _ => A) R} (h : G.IsSymmetric) : G.mixed.IsSymmetric := fun π i σ => by
  simp only [payoff_mixed, expected]
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (.refl A)) _ _ fun s => ?_
  have hs : Equiv.arrowCongr π.symm (.refl A) s = s ∘ π := rfl
  rw [hs, h π i s, ← Equiv.prod_comp π]
  rfl

/-- **A symmetric finite game has a symmetric equilibrium**: one in which all players use the same
mixed strategy. -/
theorem IsSymmetric.exists_isNash_mixed [Fintype A] [Nonempty A] {G : Game N (fun _ => A) ℝ}
    (h : G.IsSymmetric) : ∃ τ : StdSimplex ℝ A, G.mixed.IsNash fun _ => τ := by
  cases isEmpty_or_nonempty N with
  | inl _ => exact ⟨Classical.arbitrary _, fun i => isEmptyElim i⟩
  | inr hN =>
    obtain ⟨i₀⟩ := hN
    obtain ⟨p, hp, hle⟩ := exists_forall_le_average (N := Unit) (S := fun _ => A)
      (fun _ p => G.pureValue i₀ fun _ => p ()) fun _ a =>
        ((G.continuous_pureValue i₀ a).comp (by fun_prop)).continuousOn
    let τ := ofSimplex (p ()) (hp ())
    refine ⟨τ, isNash_mixed_iff.mpr fun i a => ?_⟩
    have h₀ : G.mixed.payoff i₀ (update (fun _ => τ) i₀ (.single a)) ≤
        G.mixed.payoff i₀ fun _ => τ := by
      conv_rhs => rw [← update_eq_self i₀ fun _ => τ, payoff_mixed_update]
      simp only [payoff_mixed_eq_pureValue]
      exact hle () a
    have hi (σ : N → StdSimplex ℝ A) :
        G.mixed.payoff i σ = G.mixed.payoff i₀ (σ ∘ Equiv.swap i₀ i) := by
      rw [← h.mixed, Equiv.swap_apply_left]
    rw [hi, hi]
    have hσ : update (fun _ => τ) i (.single a) ∘ Equiv.swap i₀ i =
        update (fun _ => τ) i₀ (.single a) := by
      funext j
      rcases eq_or_ne j i₀ with rfl | hj
      · simp
      · have : Equiv.swap i₀ i j ≠ i := fun h => hj (by
          rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h)
        simp [update_of_ne hj, update_of_ne this]
    rw [hσ]
    exact h₀

end Symmetric

end Game

end GameTheory
