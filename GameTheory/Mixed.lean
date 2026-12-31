/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Mixed strategies

In the mixed extension of a finite game a strategy of player `i` is a probability distribution on
`S i`, a point of Mathlib's `Convexity.StdSimplex R (S i)`. The players choose independently, and
the payoff is the expected payoff. The probabilities are in an ordered field `R`, for example `ℚ` or
`ℝ`.

* `Game.mixed`: the mixed extension, again a `Game`. A mixed equilibrium is `G.mixed.IsNash σ`.
* `Game.isNash_mixed_iff`: a profile is a mixed equilibrium iff no player gains by a change to a
  pure strategy.
* `Game.isNash_mixed_iff_support`: this holds iff every strategy that is used with positive
  probability is a best response.
* `Game.isNash_mixed_single_iff`: pure equilibria are the mixed equilibria in pure strategies.
* `Game.IsNash.weight_eq_zero`: a strategy that is strictly dominated by a mixed strategy is not
  used in a mixed equilibrium.

That every finite game with real payoffs has a mixed equilibrium is Nash's theorem, proved in
`GameTheory.Nash`. For zero-sum games `GameTheory.ZeroSum` has a proof by the minimax theorem.

## References

* J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54 (1951)
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, chapter 3
-/

@[expose] public section

namespace GameTheory

open Function Convexity

variable {N : Type*} [Fintype N] [DecidableEq N] {S : N → Type*} [∀ i, Fintype (S i)]
  {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The expected value of `f` if each player `i` chooses independently according to `σ i`. -/
def expected (σ : ∀ i, StdSimplex R (S i)) (f : (∀ i, S i) → R) : R :=
  ∑ s, (∏ i, (σ i).weights (s i)) * f s

section Expected

variable (σ : ∀ i, StdSimplex R (S i)) {f g : (∀ i, S i) → R}

omit [IsStrictOrderedRing R] in
/-- The probabilities of all profiles add up to 1. -/
theorem sum_prod_weights : ∑ s : ∀ i, S i, ∏ i, (σ i).weights (s i) = 1 := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp

omit [IsStrictOrderedRing R] in
/-- The expected value of a constant is the constant. -/
theorem expected_const (c : R) : expected σ (fun _ => c) = c := by
  rw [expected, ← Finset.sum_mul, sum_prod_weights, one_mul]

/-- The expected value is monotone. -/
theorem expected_mono (h : ∀ s, f s ≤ g s) : expected σ f ≤ expected σ g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s)
    (Finset.prod_nonneg fun i _ => (σ i).weights_nonneg _)

/-- If `f` is smaller than `g` at every profile, then it has a smaller expected value. -/
theorem expected_lt (h : ∀ s, f s < g s) : expected σ f < expected σ g := by
  have hw (s : ∀ i, S i) : 0 ≤ ∏ i, (σ i).weights (s i) :=
    Finset.prod_nonneg fun i _ => (σ i).weights_nonneg _
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset (∀ i, S i)), (∏ i, (σ i).weights (s i)) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [sum_prod_weights]; exact one_ne_zero)
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s).le (hw s))
    ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left (h s) ((hw s).lt_of_ne hs.symm)⟩

omit [IsStrictOrderedRing R] in
/-- If player `i` changes to `τ`, then one can first draw the strategies of all players from `σ` and
then replace that of player `i` by a draw from `τ`. -/
theorem expected_update (i : N) (τ : StdSimplex R (S i)) :
    expected (update σ i τ) f = ∑ a, τ.weights a * expected σ (fun s => f (update s i a)) := by
  have hprod (s : ∀ i, S i) : ∏ j, (σ j).weights (s j) =
      (σ i).weights (s i) * ∏ j ∈ Finset.univ.erase i, (σ j).weights (s j) :=
    (Finset.mul_prod_erase _ (fun j => (σ j).weights (s j)) (Finset.mem_univ i)).symm
  have hprod' (s : ∀ i, S i) : ∏ j, (update σ i τ j).weights (s j) =
      τ.weights (s i) * ∏ j ∈ Finset.univ.erase i, (σ j).weights (s j) := by
    rw [← Finset.mul_prod_erase _ (fun j => (update σ i τ j).weights (s j)) (Finset.mem_univ i),
      update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  have hrest (s : ∀ i, S i) (a : S i) :
      ∏ j ∈ Finset.univ.erase i, (σ j).weights (update s i a j) =
        ∏ j ∈ Finset.univ.erase i, (σ j).weights (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  calc expected (update σ i τ) f
      = ∑ s, ∑ b, (σ i).weights b * (τ.weights (s i) *
          (∏ j ∈ Finset.univ.erase i, (σ j).weights (s j)) * f s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul, hprod']
    _ = ∑ s, ∑ a, τ.weights a * ((∏ j, (σ j).weights (s j)) * f (update s i a)) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        refine Finset.sum_nbij' (fun q => (update q.1 i q.2, q.1 i))
          (fun q => (update q.1 i q.2, q.1 i)) ?_ ?_ ?_ ?_ ?_
        · simp
        · simp
        · rintro ⟨s, a⟩ _; simp
        · rintro ⟨s, a⟩ _; simp
        · rintro ⟨s, a⟩ _
          simp only [update_idem, update_eq_self, hprod, update_self, hrest]
          ring
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [expected, Finset.mul_sum]

theorem expected_update_single (i : N) (a : S i) :
    expected (update σ i (.single a)) f = expected σ (fun s => f (update s i a)) := by
  classical
  rw [expected_update, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

/-- If all players choose pure strategies, the expected value is the value at their profile. -/
theorem expected_single (s : ∀ i, S i) :
    expected (fun i => (.single (s i) : StdSimplex R (S i))) f = f s := by
  classical
  rw [expected, Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    obtain ⟨i, hi⟩ := ne_iff.mp ht
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp [Ne.symm hi]
  · simp

end Expected

namespace Game

variable (G : Game N S R)

/-- The mixed extension of a finite game: strategies are probability distributions on the strategies
of `G`, and payoffs are expected payoffs. -/
def mixed : Game N (fun i => StdSimplex R (S i)) R where
  payoff i σ := expected σ (G.payoff i)

variable {G} {σ : ∀ i, StdSimplex R (S i)}

omit [IsStrictOrderedRing R] in
/-- The payoff in the mixed extension is the expected payoff. -/
theorem payoff_mixed (i : N) : G.mixed.payoff i σ = expected σ (G.payoff i) := rfl

/-- On pure strategies the mixed extension has the payoffs of the game. -/
theorem payoff_mixed_single (i : N) (s : ∀ i, S i) :
    G.mixed.payoff i (fun j => .single (s j)) = G.payoff i s := expected_single s

/-- The payoff of a mixed strategy is the average of the payoffs of pure strategies. -/
theorem payoff_mixed_update (i : N) (τ : StdSimplex R (S i)) :
    G.mixed.payoff i (update σ i τ) =
      ∑ a, τ.weights a * G.mixed.payoff i (update σ i (.single a)) := by
  simp only [payoff_mixed, expected_update_single]
  exact expected_update σ i τ

private theorem average_le {A : Type*} [Fintype A] (τ : StdSimplex R A) {f : A → R} {c : R}
    (h : ∀ a, f a ≤ c) : ∑ a, τ.weights a * f a ≤ c := by
  calc ∑ a, τ.weights a * f a ≤ ∑ a, τ.weights a * c :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (τ.weights_nonneg a)
    _ = c := by rw [← Finset.sum_mul, τ.total_of_fintype, one_mul]

/-- A profile of mixed strategies is an equilibrium iff no player gains by a change to a pure
strategy. -/
theorem isNash_mixed_iff : G.mixed.IsNash σ ↔
    ∀ i a, G.mixed.payoff i (update σ i (.single a)) ≤ G.mixed.payoff i σ :=
  ⟨fun h i a => h i _, fun h i τ => by
    rw [payoff_mixed_update]; exact average_le τ (h i)⟩

/-- A profile of mixed strategies is an equilibrium iff each player uses with positive probability
only strategies that are best responses to the others. -/
theorem isNash_mixed_iff_support : G.mixed.IsNash σ ↔ ∀ i a, (σ i).weights a ≠ 0 →
    ∀ b, G.mixed.payoff i (update σ i (.single b)) ≤ G.mixed.payoff i (update σ i (.single a)) := by
  have havg (i : N) : G.mixed.payoff i σ =
      ∑ a, (σ i).weights a * G.mixed.payoff i (update σ i (.single a)) := by
    rw [← payoff_mixed_update, update_eq_self]
  rw [isNash_mixed_iff]
  constructor
  · intro h i a ha b
    refine (h i b).trans (le_of_not_gt fun hlt => ?_)
    refine (lt_irrefl (G.mixed.payoff i σ)) ?_
    conv_lhs => rw [havg i]
    calc ∑ a, (σ i).weights a * G.mixed.payoff i (update σ i (.single a))
        < ∑ a, (σ i).weights a * G.mixed.payoff i σ :=
          Finset.sum_lt_sum
            (fun c _ => mul_le_mul_of_nonneg_left (h i c) ((σ i).weights_nonneg c))
            ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hlt
              (((σ i).weights_nonneg a).lt_of_ne ha.symm)⟩
      _ = G.mixed.payoff i σ := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  · intro h i b
    rw [havg i]
    calc G.mixed.payoff i (update σ i (.single b))
        = ∑ a, (σ i).weights a * G.mixed.payoff i (update σ i (.single b)) := by
          rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          by_cases ha : (σ i).weights a = 0
          · simp [ha]
          · exact mul_le_mul_of_nonneg_left (h i a ha b) ((σ i).weights_nonneg a)

/-- The pure equilibria of a game are the equilibria of the mixed extension in which nobody
randomises. -/
theorem isNash_mixed_single_iff {s : ∀ i, S i} :
    G.mixed.IsNash (fun i => .single (s i)) ↔ G.IsNash s := by
  rw [isNash_mixed_iff]
  refine forall_congr' fun i => forall_congr' fun a => ?_
  rw [payoff_mixed_single, payoff_mixed, expected_update_single, expected_single]

variable (G) in
/-- The mixed strategy `τ` of player `i` has a higher expected payoff than the pure strategy `b`
whatever the others do. -/
def StrictlyDominatesMixed (i : N) (τ : StdSimplex R (S i)) (b : S i) : Prop :=
  ∀ s : ∀ i, S i, G.payoff i (update s i b) < ∑ a, τ.weights a * G.payoff i (update s i a)

omit [Fintype N] in
/-- Dominance by a pure strategy is a case of dominance by a mixed one. -/
theorem StrictlyDominates.mixed {i : N} {a b : S i} (h : G.StrictlyDominates i a b) :
    G.StrictlyDominatesMixed i (.single a) b := fun s => by
  classical
  rw [Finset.sum_eq_single a]
  · simpa using h s
  · intro c _ hc; simp [hc.symm]
  · simp

/-- A pure strategy that is strictly dominated by a mixed one has probability zero in every mixed
equilibrium. -/
theorem IsNash.weight_eq_zero (h : G.mixed.IsNash σ) {i : N} {τ : StdSimplex R (S i)} {b : S i}
    (hb : G.StrictlyDominatesMixed i τ b) : (σ i).weights b = 0 := by
  by_contra hne
  have h1 : G.mixed.payoff i (update σ i (.single b)) < G.mixed.payoff i (update σ i τ) := by
    rw [payoff_mixed, payoff_mixed, expected_update_single, expected_update]
    refine (expected_lt σ hb).trans_eq ?_
    simp only [expected, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  refine h1.not_ge ?_
  rw [payoff_mixed_update]
  exact average_le τ (isNash_mixed_iff_support.mp h i b hne)

end Game

end GameTheory
