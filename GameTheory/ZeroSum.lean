/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Mixed
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Sion

/-!
# Zero-sum games and the minimax theorem

A game with players `0` and `1` is zero-sum if the two payoffs add up to zero at each profile. The
minimax theorem of von Neumann is derived from Mathlib's version of Sion's theorem.

* `bilinear_minimax`: for a finite matrix `A`, the largest payoff that the row player can guarantee
  equals the smallest payoff that the column player can enforce, and both are attained.
* `Game.IsZeroSum.exists_isNash`: a finite zero-sum game has an equilibrium in mixed strategies.
* `Game.IsZeroSum.payoff_eq`, `Game.IsZeroSum.isNash_exchange`: all equilibria give the same
  payoffs, and their strategies can be exchanged.
* `Game.IsZeroSum.isNash_iff_isSaddlePointOn`: equilibria are saddle points of the payoff.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen 100 (1928)
* M. Sion, *On general minimax theorems*, Pacific Journal of Mathematics 8 (1958)
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, section 2.5
-/

@[expose] public section

namespace GameTheory

open Function Convexity

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The expected payoff if the row is drawn from `x`, the column from `y`, and `A i j` is the payoff
at row `i` and column `j`. -/
def matrixPayoff (A : m → n → ℝ) (x : StdSimplex ℝ m) (y : StdSimplex ℝ n) : ℝ :=
  ∑ i, ∑ j, x.weights i * y.weights j * A i j

variable (A : m → n → ℝ)

theorem matrixPayoff_eq_sum_left (x : StdSimplex ℝ m) (y : StdSimplex ℝ n) :
    matrixPayoff A x y = ∑ i, x.weights i * ∑ j, y.weights j * A i j := by
  simp only [matrixPayoff, Finset.mul_sum, mul_assoc]

theorem matrixPayoff_eq_sum_right (x : StdSimplex ℝ m) (y : StdSimplex ℝ n) :
    matrixPayoff A x y = ∑ j, y.weights j * ∑ i, x.weights i * A i j := by
  rw [matrixPayoff, Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The set of weight functions of probability distributions on `m`. -/
private def simplex (m : Type*) [Fintype m] : Set (m → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

private noncomputable def ofSimplex (f : m → ℝ) (hf : f ∈ simplex m) : StdSimplex ℝ m where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := hf.1 i
  total := by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact hf.2

private theorem mem_simplex (x : StdSimplex ℝ m) : ⇑x.weights ∈ simplex m :=
  ⟨x.weights_nonneg, x.total_of_fintype⟩

private theorem simplex_nonempty [Nonempty m] : (simplex m).Nonempty :=
  ⟨_, mem_simplex (Classical.arbitrary (StdSimplex ℝ m))⟩

private theorem convex_simplex : Convex ℝ (simplex m) := by
  rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hf i)) (mul_nonneg hb (hg i))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hf', hg', hab]

private theorem isCompact_simplex : IsCompact (simplex m) := by
  refine (isCompact_univ_pi fun _ : m => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun f hf i _ => ⟨hf.1 i, ?_⟩
  · have : simplex m = (⋂ i, {f | 0 ≤ f i}) ∩ {f | ∑ i, f i = 1} := by
      ext f; simp [simplex]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [← hf.2]
    exact Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)

/-- There is a pair of mixed strategies from which neither side gains by leaving: a saddle point of
the expected payoff. -/
theorem exists_saddlePoint [Nonempty m] [Nonempty n] : ∃ x₀ y₀,
    (∀ x, matrixPayoff A x y₀ ≤ matrixPayoff A x₀ y₀) ∧
      ∀ y, matrixPayoff A x₀ y₀ ≤ matrixPayoff A x₀ y := by
  let f (y : n → ℝ) (x : m → ℝ) : ℝ := ∑ i, ∑ j, x i * y j * A i j
  have hlin₁ (x : m → ℝ) (y y' : n → ℝ) (a b : ℝ) :
      f (a • y + b • y') x = a * f y x + b * f y' x := by
    simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlin₂ (y : n → ℝ) (x x' : m → ℝ) (a b : ℝ) :
      f y (a • x + b • x') = a * f y x + b * f y x' := by
    simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨y, hy, x, hx, h⟩ := Sion.exists_isSaddlePointOn (f := f) simplex_nonempty convex_simplex
    isCompact_simplex
    (fun x _ => (by fun_prop : Continuous fun y => f y x).continuousOn.lowerSemicontinuousOn)
    (fun x _ => ConvexOn.quasiconvexOn
      ⟨convex_simplex, fun y _ y' _ a b _ _ _ => (hlin₁ x y y' a b).le⟩)
    convex_simplex simplex_nonempty isCompact_simplex
    (fun y _ => (by fun_prop : Continuous fun x => f y x).continuousOn.upperSemicontinuousOn)
    (fun y _ => ConcaveOn.quasiconcaveOn
      ⟨convex_simplex, fun x _ x' _ a b _ _ _ => (hlin₂ y x x' a b).ge⟩)
  refine ⟨ofSimplex x hx, ofSimplex y hy, fun x' => ?_, fun y' => ?_⟩
  · exact h y hy _ (mem_simplex x')
  · exact h _ (mem_simplex y') x hx

/-- The payoffs of a mixed strategy of the row player are bounded below, so their infimum is a true
one. -/
theorem bddBelow_payoff (x : StdSimplex ℝ m) :
    BddBelow (Set.range fun y => matrixPayoff A x y) := by
  refine ⟨-∑ j, |∑ i, x.weights i * A i j|, ?_⟩
  rintro _ ⟨y, rfl⟩
  dsimp only
  rw [matrixPayoff_eq_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  calc -|∑ i, x.weights i * A i j| ≤ y.weights j * -|∑ i, x.weights i * A i j| := by
        nlinarith [abs_nonneg (∑ i, x.weights i * A i j), y.weights_apply_le_one j]
    _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le _) (y.weights_nonneg j)

/-- The payoffs against a mixed strategy of the column player are bounded above, so their supremum
is a true one. -/
theorem bddAbove_payoff (y : StdSimplex ℝ n) :
    BddAbove (Set.range fun x => matrixPayoff A x y) := by
  refine ⟨∑ i, |∑ j, y.weights j * A i j|, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [matrixPayoff_eq_sum_left]
  refine Finset.sum_le_sum fun i _ => ?_
  calc _ ≤ x.weights i * |∑ j, y.weights j * A i j| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (x.weights_nonneg i)
    _ ≤ _ := by
        nlinarith [abs_nonneg (∑ j, y.weights j * A i j), x.weights_apply_le_one i]

/-- **The minimax theorem of von Neumann.** For a finite nonempty matrix there is a number `v`, the
value, which is the largest payoff that the row player can guarantee and the smallest one that the
column player can enforce. Both are attained. The infima and suprema are over nonempty bounded sets,
see `bddBelow_payoff` and `bddAbove_payoff`. -/
theorem bilinear_minimax [Nonempty m] [Nonempty n] : ∃ v,
    IsGreatest (Set.range fun x => ⨅ y, matrixPayoff A x y) v ∧
      IsLeast (Set.range fun y => ⨆ x, matrixPayoff A x y) v := by
  obtain ⟨x₀, y₀, hx, hy⟩ := exists_saddlePoint A
  refine ⟨matrixPayoff A x₀ y₀, ⟨⟨x₀, ?_⟩, ?_⟩, ⟨y₀, ?_⟩, ?_⟩
  · exact le_antisymm (ciInf_le (bddBelow_payoff A x₀) y₀) (le_ciInf hy)
  · rintro _ ⟨x, rfl⟩
    exact (ciInf_le (bddBelow_payoff A x) y₀).trans (hx x)
  · exact le_antisymm (ciSup_le hx) (le_ciSup (bddAbove_payoff A y₀) x₀)
  · rintro _ ⟨y, rfl⟩
    exact (hy y).trans (le_ciSup (bddAbove_payoff A y) x₀)

/-- The minimax theorem as an equation. -/
theorem iSup_iInf_eq_iInf_iSup [Nonempty m] [Nonempty n] :
    ⨆ x, ⨅ y, matrixPayoff A x y = ⨅ y, ⨆ x, matrixPayoff A x y := by
  obtain ⟨v, h₁, h₂⟩ := bilinear_minimax A
  exact h₁.csSup_eq.trans h₂.csInf_eq.symm

end Matrix

variable {S : Fin 2 → Type*}

/-- The profile in which player `0` plays `a` and player `1` plays `b`. -/
def pair (a : S 0) (b : S 1) : ∀ i, S i := Fin.cons a (Fin.cons b finZeroElim)

@[simp] theorem pair_zero (a : S 0) (b : S 1) : pair a b 0 = a := rfl

@[simp] theorem pair_one (a : S 0) (b : S 1) : pair a b 1 = b := rfl

theorem pair_eta (s : ∀ i, S i) : pair (s 0) (s 1) = s := by
  funext i; fin_cases i <;> rfl

@[simp] theorem update_pair_zero (a a' : S 0) (b : S 1) : update (pair a b) 0 a' = pair a' b := by
  funext i; fin_cases i <;> rfl

@[simp] theorem update_pair_one (a : S 0) (b b' : S 1) : update (pair a b) 1 b' = pair a b' := by
  funext i; fin_cases i <;> rfl

namespace Game

/-- In a two-player game, a profile is an equilibrium iff neither player gains by a change. -/
theorem isNash_pair_iff {R : Type*} [Preorder R] {G : Game (Fin 2) S R} {a : S 0} {b : S 1} :
    G.IsNash (pair a b) ↔ (∀ a', G.payoff 0 (pair a' b) ≤ G.payoff 0 (pair a b)) ∧
      ∀ b', G.payoff 1 (pair a b') ≤ G.payoff 1 (pair a b) := by
  rw [IsNash, Fin.forall_fin_two]
  simp

/-- The two payoffs add up to zero at each profile. -/
def IsZeroSum {R : Type*} [AddGroup R] (G : Game (Fin 2) S R) : Prop :=
  ∀ s, G.payoff 0 s + G.payoff 1 s = 0

section Pure

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {G : Game (Fin 2) S R}

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem IsZeroSum.payoff_one (h : G.IsZeroSum) (s : ∀ i, S i) :
    G.payoff 1 s = -G.payoff 0 s := (neg_eq_of_add_eq_zero_right (h s)).symm

/-- In a zero-sum game a profile is an equilibrium iff it is a saddle point of the payoff of player
`0`, which this player maximises and the other one minimises. -/
theorem IsZeroSum.isNash_iff_isSaddlePointOn (h : G.IsZeroSum) {a : S 0} {b : S 1} :
    G.IsNash (pair a b) ↔
      IsSaddlePointOn Set.univ Set.univ (fun b a => G.payoff 0 (pair a b)) b a := by
  rw [isNash_pair_iff]
  simp only [h.payoff_one, neg_le_neg_iff, IsSaddlePointOn, Set.mem_univ, forall_const]
  exact ⟨fun ⟨h₁, h₂⟩ b' a' => (h₁ a').trans (h₂ b'), fun h' => ⟨h' b, fun b' => h' b' a⟩⟩

/-- All equilibria of a zero-sum game give the same payoffs. -/
theorem IsZeroSum.payoff_eq (h : G.IsZeroSum) {s t : ∀ i, S i} (hs : G.IsNash s)
    (ht : G.IsNash t) (i : Fin 2) : G.payoff i s = G.payoff i t := by
  rw [← pair_eta s] at hs ⊢
  rw [← pair_eta t] at ht ⊢
  rw [h.isNash_iff_isSaddlePointOn] at hs ht
  have h0 : G.payoff 0 (pair (s 0) (s 1)) = G.payoff 0 (pair (t 0) (t 1)) :=
    le_antisymm ((hs (t 1) trivial (s 0) trivial).trans (ht (t 1) trivial (s 0) trivial))
      ((ht (s 1) trivial (t 0) trivial).trans (hs (s 1) trivial (t 0) trivial))
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, h.payoff_one, h0]

/-- The strategies of two equilibria of a zero-sum game can be exchanged. -/
theorem IsZeroSum.isNash_exchange (h : G.IsZeroSum) {s t : ∀ i, S i} (hs : G.IsNash s)
    (ht : G.IsNash t) : G.IsNash (pair (s 0) (t 1)) := by
  rw [← pair_eta s] at hs
  rw [← pair_eta t] at ht
  rw [h.isNash_iff_isSaddlePointOn] at hs ht ⊢
  exact ht.swap_left (Set.mem_univ _) (Set.mem_univ _) hs

end Pure

section Mixed

variable [∀ i, Fintype (S i)] {G : Game (Fin 2) S ℝ}

/-- The mixed extension of a zero-sum game is zero-sum. -/
theorem IsZeroSum.mixed (h : G.IsZeroSum) : G.mixed.IsZeroSum := fun σ => by
  simp only [payoff_mixed, expected, ← Finset.sum_add_distrib, ← mul_add, h _, mul_zero,
    Finset.sum_const_zero]

theorem payoff_mixed_pair (i : Fin 2) (x : StdSimplex ℝ (S 0)) (y : StdSimplex ℝ (S 1)) :
    G.mixed.payoff i (pair (S := fun i => StdSimplex ℝ (S i)) x y) =
      matrixPayoff (fun a b => G.payoff i (pair a b)) x y := by
  rw [matrixPayoff, ← Fintype.sum_prod_type', payoff_mixed, expected]
  refine Finset.sum_nbij' (fun s => (s 0, s 1)) (fun q => pair q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact fun s _ => pair_eta s
  · simp
  · intro s _
    simp only [Fin.prod_univ_two, pair_zero, pair_one, pair_eta]

/-- **A finite zero-sum game has an equilibrium in mixed strategies.** -/
theorem IsZeroSum.exists_isNash [∀ i, Nonempty (S i)] (h : G.IsZeroSum) :
    ∃ σ, G.mixed.IsNash σ := by
  obtain ⟨x, y, hx, hy⟩ := exists_saddlePoint fun a b => G.payoff 0 (pair a b)
  refine ⟨pair (S := fun i => StdSimplex ℝ (S i)) x y, isNash_pair_iff.mpr ⟨fun x' => ?_,
    fun y' => ?_⟩⟩
  · rw [payoff_mixed_pair, payoff_mixed_pair]
    exact hx x'
  · rw [h.mixed.payoff_one, h.mixed.payoff_one, neg_le_neg_iff, payoff_mixed_pair,
      payoff_mixed_pair]
    exact hy y'

/-- The payoff of player `0` in any mixed equilibrium of a finite zero-sum game is the value of the
game: what player `0` can guarantee at most, and what player `1` can enforce at least. -/
theorem IsZeroSum.isGreatest_isLeast (h : G.IsZeroSum) {σ : ∀ i, StdSimplex ℝ (S i)}
    (hσ : G.mixed.IsNash σ) :
    IsGreatest (Set.range fun x => ⨅ y, matrixPayoff (fun a b => G.payoff 0 (pair a b)) x y)
        (G.mixed.payoff 0 σ) ∧
      IsLeast (Set.range fun y => ⨆ x, matrixPayoff (fun a b => G.payoff 0 (pair a b)) x y)
        (G.mixed.payoff 0 σ) := by
  have : Nonempty (S 0) := (σ 0).nonempty
  have : Nonempty (S 1) := (σ 1).nonempty
  have : Nonempty (StdSimplex ℝ (S 0)) := ⟨σ 0⟩
  have : Nonempty (StdSimplex ℝ (S 1)) := ⟨σ 1⟩
  set A := fun a b => G.payoff 0 (pair a b)
  rw [← pair_eta σ, isNash_pair_iff] at hσ
  rw [← pair_eta σ]
  simp only [h.mixed.payoff_one, neg_le_neg_iff, payoff_mixed_pair] at hσ ⊢
  obtain ⟨hx, hy⟩ := hσ
  refine ⟨⟨⟨σ 0, ?_⟩, ?_⟩, ⟨σ 1, ?_⟩, ?_⟩
  · exact le_antisymm (ciInf_le (bddBelow_payoff A _) (σ 1)) (le_ciInf hy)
  · rintro _ ⟨x, rfl⟩
    exact (ciInf_le (bddBelow_payoff A x) (σ 1)).trans (hx x)
  · exact le_antisymm (ciSup_le hx) (le_ciSup (bddAbove_payoff A _) (σ 0))
  · rintro _ ⟨y, rfl⟩
    exact (hy y).trans (le_ciSup (bddAbove_payoff A y) (σ 0))

end Mixed

end Game

end GameTheory
