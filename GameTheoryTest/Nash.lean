/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import GameTheoryTest.Examples

/-! Mixed equilibria of small games, all of them computed, next to what Nash's theorem says; and
games that show which hypotheses it needs. -/

namespace GameTheoryTest

open GameTheory Convexity Function

/-! ### Matching pennies -/

/-- There is exactly one equilibrium. That it exists is Nash's theorem here. In `Examples.lean` it
is the minimax theorem. -/
example : ∃! σ, pennies.mixed.IsNash σ := by
  obtain ⟨σ, hσ⟩ := pennies.exists_isNash_mixed
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  have hs := (isNash_pennies_iff σ).mp hσ
  have ht := (isNash_pennies_iff τ).mp hτ
  funext i
  ext b
  have h1 := (σ i).total_of_fintype
  have h2 := (τ i).total_of_fintype
  simp only [Fintype.sum_bool] at h1 h2
  cases b <;> linarith [hs i, ht i]

/-- It is not symmetric, as one player wants equal sides and the other one different sides. -/
example : ¬ pennies.IsSymmetric := fun h => by
  have := h (Equiv.swap 0 1) 0 ![true, true]
  norm_num [pennies, bimatrix] at this

/-! ### Rock, paper, scissors -/

/-- `0` is rock, `1` is paper, `2` is scissors. Each beats the one before it. -/
def rps : Game (Fin 2) (fun _ => Fin 3) ℝ where
  payoff i s := if s i = s i.rev then 0 else if s i = s i.rev + 1 then 1 else -1

theorem isZeroSum_rps : rps.IsZeroSum := by
  intro s
  have key : ∀ a b : Fin 3, a = b ∨
      a ≠ b ∧ b ≠ a ∧ (a = b + 1 ∧ b ≠ a + 1 ∨ a ≠ b + 1 ∧ b = a + 1) := by decide
  change (if s 0 = s 1 then (0 : ℝ) else if s 0 = s 1 + 1 then 1 else -1) +
    (if s 1 = s 0 then 0 else if s 1 = s 0 + 1 then 1 else -1) = 0
  rcases key (s 0) (s 1) with h | ⟨h, h', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h', ite_eq_left h1, ite_eq_right h2]; norm_num
  · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h1, ite_eq_left h2]; norm_num

theorem isSymmetric_rps : rps.IsSymmetric := by
  intro π i s
  have : (π i).rev = π i.rev := by revert π i; decide
  simp only [rps, comp_apply, this]

theorem matrixPayoff_rps (x y : StdSimplex ℝ (Fin 3)) :
    matrixPayoff (fun a b => rps.payoff 0 (pair (S := fun _ => Fin 3) a b)) x y =
      x.weights 0 * (y.weights 2 - y.weights 1) + x.weights 1 * (y.weights 0 - y.weights 2) +
        x.weights 2 * (y.weights 1 - y.weights 0) := by
  have h (a b : Fin 3) : rps.payoff 0 (pair (S := fun _ => Fin 3) a b) =
      ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] a b := by
    have h0 : (0 : Fin 2).rev = 1 := rfl
    simp only [rps, h0, pair_zero, pair_one]
    fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff]
  simp only [matrixPayoff_eq_sum_left, h, Fin.sum_univ_three]
  simp
  ring

/-- **The only equilibrium of rock, paper, scissors**: both use each of the three with probability
1/3. -/
theorem isNash_rps_iff (σ : Fin 2 → StdSimplex ℝ (Fin 3)) :
    rps.mixed.IsNash σ ↔ ∀ i a, (σ i).weights a = 1 / 3 := by
  rw [← pair_eta σ, Game.isNash_pair_iff, Fin.forall_fin_two]
  simp only [isZeroSum_rps.mixed.payoff_one, neg_le_neg_iff, Game.payoff_mixed_pair,
    matrixPayoff_rps, pair_zero, pair_one, Fin.forall_fin_succ]
  have hx := (σ 0).total_of_fintype
  have hy := (σ 1).total_of_fintype
  simp only [Fin.sum_univ_three] at hx hy
  constructor
  · rintro ⟨h0, h1⟩
    have a0 := h0 (.single 0)
    have a1 := h0 (.single 1)
    have a2 := h0 (.single 2)
    have b0 := h1 (.single 0)
    have b1 := h1 (.single 1)
    have b2 := h1 (.single 2)
    simp at a0 a1 a2 b0 b1 b2
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · rintro ⟨⟨x0, x1, x2⟩, y0, y1, y2⟩
    simp at x0 x1 x2 y0 y1 y2
    simp only [x0, x1, x2, y0, y1, y2]
    exact ⟨fun x => by ring_nf; rfl, fun y => by ring_nf; rfl⟩

/-- By symmetry there is an equilibrium in which both do the same. So it is this one. -/
example : ∃ τ : StdSimplex ℝ (Fin 3), rps.mixed.IsNash (fun _ => τ) ∧ ∀ a, τ.weights a = 1 / 3 := by
  obtain ⟨τ, hτ⟩ := isSymmetric_rps.exists_isNash_mixed
  exact ⟨τ, hτ, (isNash_rps_iff _).mp hτ 0⟩

/-! ### Battle of the sexes -/

/-- The battle of the sexes with real payoffs. -/
def sexesReal : Game (Fin 2) (fun _ => Bool) ℝ := bimatrix (2, 1) (0, 0) (0, 0) (1, 2)

/-- **All equilibria of the battle of the sexes.** Written as the probabilities of `true` they are
0 and 0, 1 and 1, and the mixed one 1/3 and 2/3. -/
theorem isNash_sexesReal_iff (σ : Fin 2 → StdSimplex ℝ Bool) :
    sexesReal.mixed.IsNash σ ↔
      ((σ 0).weights true, (σ 1).weights true) ∈
        ({(0, 0), (1, 1), (1 / 3, 2 / 3)} : Set (ℝ × ℝ)) := by
  have weight_false (x : StdSimplex ℝ Bool) : x.weights false = 1 - x.weights true := by
    have := x.total_of_fintype
    simp only [Fintype.sum_bool] at this
    linarith
  have pay0 (x y : StdSimplex ℝ Bool) :
      matrixPayoff (fun a b => sexesReal.payoff 0 (pair (S := fun _ => Bool) a b)) x y =
        2 * (1 - x.weights true) * (1 - y.weights true) + x.weights true * y.weights true := by
    simp [matrixPayoff, sexesReal, bimatrix, weight_false]
    ring
  have pay1 (x y : StdSimplex ℝ Bool) :
      matrixPayoff (fun a b => sexesReal.payoff 1 (pair (S := fun _ => Bool) a b)) x y =
        (1 - x.weights true) * (1 - y.weights true) + 2 * x.weights true * y.weights true := by
    simp [matrixPayoff, sexesReal, bimatrix, weight_false]
    ring
  rw [← pair_eta σ, Game.isNash_pair_iff]
  simp only [Game.payoff_mixed_pair, pay0, pay1, pair_zero, pair_one, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  have hp0 := (σ 0).weights_nonneg true
  have hp1 := (σ 0).weights_apply_le_one true
  have hq0 := (σ 1).weights_nonneg true
  have hq1 := (σ 1).weights_apply_le_one true
  constructor
  · rintro ⟨h0, h1⟩
    have a := h0 (.single true)
    have b := h0 (.single false)
    have c := h1 (.single true)
    have d := h1 (.single false)
    simp only [StdSimplex.weights_single, Finsupp.single_eq_same, ne_eq,
      Bool.true_eq_false, not_false_eq_true, Finsupp.single_eq_of_ne] at a b c d
    generalize (σ 0).weights true = p at *
    generalize (σ 1).weights true = q at *
    rcases lt_trichotomy q (2 / 3) with hq | hq | hq
    · have hp : p = 0 := le_antisymm (by nlinarith) hp0
      subst hp
      exact .inl ⟨rfl, by linarith⟩
    · subst hq
      exact .inr (.inr ⟨by linarith, rfl⟩)
    · have hp : p = 1 := le_antisymm hp1 (by nlinarith)
      subst hp
      exact .inr (.inl ⟨rfl, by linarith⟩)
  · have h0 (x : StdSimplex ℝ Bool) := x.weights_nonneg true
    have h1 (x : StdSimplex ℝ Bool) := x.weights_apply_le_one true
    rintro (⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩) <;> rw [hp, hq] <;>
      exact ⟨fun x => by linarith [h0 x, h1 x], fun y => by linarith [h0 y, h1 y]⟩

/-! ### Symmetric games -/

/-- For two players, symmetry is what one expects: player 1 gets what player 0 would get if the two
exchanged their strategies. -/
example {A : Type} (G : Game (Fin 2) (fun _ => A) ℝ) :
    G.IsSymmetric ↔ ∀ a b, G.payoff 1 ![a, b] = G.payoff 0 ![b, a] := by
  have hswap (a b : A) : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h a b
    rw [← hswap a b, ← h (Equiv.swap 0 1) 0, Equiv.swap_apply_left]
  · intro h π i s
    have hs : s = ![s 0, s 1] := by funext i; fin_cases i <;> rfl
    have hπ : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
    rcases hπ π with rfl | rfl
    · rfl
    · rw [hs, hswap]
      fin_cases i
      · simpa using h (s 0) (s 1)
      · simpa using (h (s 1) (s 0)).symm

/-- Three players choose yes or no, and each gets 1 for the own yes. -/
def ownYes : Game (Fin 3) (fun _ => Bool) ℤ where
  payoff i s := if s i then 1 else 0

/-- For three players the direction of the permutation matters. This game is symmetric, but it does
not satisfy the similar condition with `π` on the other side. -/
example : ownYes.IsSymmetric ∧
    ¬ ∀ (π : Equiv.Perm (Fin 3)) i s, ownYes.payoff i s = ownYes.payoff (π i) (s ∘ π) :=
  ⟨fun _ _ _ => rfl, by decide +kernel⟩

/-- For three players the similar condition forces two players to have the same payoff. -/
example {A : Type} (G : Game (Fin 3) (fun _ => A) ℝ)
    (h : ∀ (π : Equiv.Perm (Fin 3)) i s, G.payoff i s = G.payoff (π i) (s ∘ π)) (s : Fin 3 → A) :
    G.payoff 0 s = G.payoff 1 s := by
  obtain ⟨π, ρ, τ, h1, h2⟩ : ∃ π ρ τ : Equiv.Perm (Fin 3), π * ρ * τ = 1 ∧ τ (ρ (π 0)) = 1 := by
    decide +kernel
  have hs : ((s ∘ π) ∘ ρ) ∘ τ = s := funext fun i => congrArg s (Equiv.congr_fun h1 i)
  rw [h π 0 s, h ρ, h τ, h2, hs]

/-- Three players sit in a circle, and each gets 1 if the next one says yes. Turning the circle
changes nothing, but exchanging two players does. So the game is not symmetric. -/
example : ¬ (⟨fun i s => if s (i + 1) then 1 else 0⟩ :
    Game (Fin 3) (fun _ => Bool) ℤ).IsSymmetric := by
  unfold Game.IsSymmetric
  decide +kernel

/-- Two people meet in a narrow corridor. They pass if they choose different sides, seen from one
end. -/
def corridor : Game (Fin 2) (fun _ => Bool) ℝ := bimatrix (0, 0) (1, 1) (1, 1) (0, 0)

/-- The game is symmetric, but in no pure equilibrium do both do the same. So a symmetric
equilibrium has to be mixed. -/
example : corridor.IsSymmetric ∧ (∀ a, ¬ corridor.IsNash fun _ => a) ∧
    ∃ τ : StdSimplex ℝ Bool, corridor.mixed.IsNash fun _ => τ := by
  have h : corridor.IsSymmetric := by
    intro π i s
    have hπ : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
    rcases hπ π with rfl | rfl <;> fin_cases i <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp [corridor, bimatrix, h0, h1]
  refine ⟨h, fun a hN => ?_, h.exists_isNash_mixed⟩
  have := hN 0 (!a)
  cases a <;> norm_num [corridor, bimatrix] at this

/-! ### The hypotheses of Nash's theorem -/

/-- What the conclusion of the theorem says, written out: the players draw independently, and no
player has a mixed strategy with a higher expected payoff against the others. -/
example {N : Type} [Fintype N] [DecidableEq N] {S : N → Type} [∀ i, Fintype (S i)]
    (G : Game N S ℝ) (σ : ∀ i, StdSimplex ℝ (S i)) : G.mixed.IsNash σ ↔
      ∀ (i : N) (τ : StdSimplex ℝ (S i)),
        ∑ s, (∏ j, (update σ i τ j).weights (s j)) * G.payoff i s ≤
          ∑ s, (∏ j, (σ j).weights (s j)) * G.payoff i s := Iff.rfl

/-- Without players there is one profile, the empty one, and it is an equilibrium because nobody can
change anything. -/
example (G : Game Empty (fun _ => Bool) ℝ) : ∃! σ, G.mixed.IsNash σ :=
  ⟨fun i => i.elim, fun i => i.elim, fun _ _ => funext fun i => i.elim⟩

/-- The theorem covers any number of players, who may have different sets of strategies. -/
example (u : Fin 3 → (∀ i : Fin 3, Fin (i + 1)) → ℝ) :
    ∃ σ, (⟨u⟩ : Game (Fin 3) (fun i => Fin (i + 1)) ℝ).mixed.IsNash σ :=
  Game.exists_isNash_mixed _

/-- A player without any strategy: then there is no profile, and so no equilibrium. -/
example (G : Game Unit (fun _ => Empty) ℝ) : ¬ ∃ σ, G.mixed.IsNash σ :=
  fun ⟨σ, _⟩ => (σ ()).nonempty.elim Empty.elim

/-- The comparison of two numbers: 1 if the first is larger, -1 if the second is, 0 if they are
equal. -/
def compareTo (a b : ℕ) : ℝ := if a = b then 0 else if b < a then 1 else -1

theorem compareTo_add (a b : ℕ) : compareTo a b + compareTo b a = 0 := by
  unfold compareTo
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.ne, h.ne', h, h.not_gt]
  · simp
  · simp [h.ne, h.ne', h, h.not_gt]

/-- Two players name a natural number each, and the larger one wins. -/
def larger : Game (Fin 2) (fun _ => ℕ) ℝ where
  payoff i s := compareTo (s i) (s i.rev)

/-- Finiteness of the strategies is needed. This game has no equilibrium in pure strategies, because
whoever does not win could have named a larger number. -/
example : ¬ ∃ s, larger.IsNash s := by
  rintro ⟨s, h⟩
  have key (i : Fin 2) : 1 ≤ larger.payoff i s := by
    refine le_of_eq_of_le ?_ (h i (s i.rev + 1))
    have : i.rev ≠ i := by revert i; decide
    simp [larger, compareTo, update_of_ne this]
  have h0 := key 0
  have h1 := key 1
  have h2 := compareTo_add (s 0) (s 1)
  have e0 : (0 : Fin 2).rev = 1 := rfl
  have e1 : (1 : Fin 2).rev = 0 := rfl
  simp only [larger, e0, e1] at h0 h1
  linarith

/-- The same game with mixed strategies, where a mixed strategy gives positive probability to
finitely many numbers. `Game.mixed` is for finite sets of strategies only, so the expected payoff is
written out. -/
noncomputable def largerMixed : Game (Fin 2) (fun _ => StdSimplex ℝ ℕ) ℝ where
  payoff i σ := ∑ a ∈ (σ i).weights.support, ∑ b ∈ (σ i.rev).weights.support,
    (σ i).weights a * (σ i.rev).weights b * compareTo a b

/-- It has no equilibrium either: against a mixed strategy with finitely many numbers one wins for
certain with a number that is larger than all of them. All payoffs are between -1 and 1, so this is
not a matter of unbounded payoffs. -/
example : ¬ ∃ σ, largerMixed.IsNash σ := by
  rintro ⟨σ, h⟩
  have key (i : Fin 2) : 1 ≤ largerMixed.payoff i σ := by
    let n := (σ i.rev).weights.support.sup id + 1
    refine le_of_eq_of_le ?_ (h i (.single n))
    have hne : i.rev ≠ i := by revert i; decide
    have hwin (b : ℕ) (hb : b ∈ (σ i.rev).weights.support) : compareTo n b = 1 := by
      have : b < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hb)
      simp [compareTo, this, this.ne']
    have htotal : ∑ b ∈ (σ i.rev).weights.support, (σ i.rev).weights b = 1 := (σ i.rev).total
    simp only [largerMixed, update_self, update_of_ne hne, StdSimplex.weights_single]
    rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton]
    refine htotal.symm.trans (Finset.sum_congr rfl fun b hb => ?_)
    simp [hwin b hb]
  have hsum : largerMixed.payoff 0 σ + largerMixed.payoff 1 σ = 0 := by
    have e0 : (0 : Fin 2).rev = 1 := rfl
    have e1 : (1 : Fin 2).rev = 0 := rfl
    simp only [largerMixed, e0, e1]
    rw [Finset.sum_comm (s := (σ 1).weights.support), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    linear_combination (σ 0).weights a * (σ 1).weights b * compareTo_add a b
  linarith [key 0, key 1]

end GameTheoryTest
