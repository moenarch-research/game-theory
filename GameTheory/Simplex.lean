/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Mixed
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Probability distributions as a compact convex set

Mixed strategies are points of Mathlib's type `Convexity.StdSimplex ℝ m`. Fixed point and minimax
theorems are about subsets of vector spaces. This file goes from one to the other: `simplex m` is
the set of weight functions `m → ℝ` of the distributions on a finite type `m`. It is convex and
compact, and nonempty if `m` is.
-/

@[expose] public section

namespace GameTheory

open Convexity

variable {m : Type*} [Fintype m]

/-- The set of weight functions of probability distributions on `m`. -/
def simplex (m : Type*) [Fintype m] : Set (m → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

/-- The distribution with a given weight function. -/
noncomputable def ofSimplex (f : m → ℝ) (hf : f ∈ simplex m) : StdSimplex ℝ m where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := hf.1 i
  total := by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact hf.2

@[simp] theorem weights_ofSimplex (f : m → ℝ) (hf : f ∈ simplex m) (i : m) :
    (ofSimplex f hf).weights i = f i := rfl

/-- The weights of a distribution are in the simplex. -/
theorem mem_simplex (x : StdSimplex ℝ m) : ⇑x.weights ∈ simplex m :=
  ⟨x.weights_nonneg, x.total_of_fintype⟩

/-- There is a distribution on every finite type that is not empty. -/
theorem simplex_nonempty [Nonempty m] : (simplex m).Nonempty :=
  ⟨_, mem_simplex (Classical.arbitrary (StdSimplex ℝ m))⟩

/-- The simplex is convex. -/
theorem convex_simplex : Convex ℝ (simplex m) := by
  rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hf i)) (mul_nonneg hb (hg i))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hf', hg', hab]

/-- The simplex is compact. -/
theorem isCompact_simplex : IsCompact (simplex m) := by
  refine (isCompact_univ_pi fun _ : m => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun f hf i _ => ⟨hf.1 i, ?_⟩
  · have : simplex m = (⋂ i, {f | 0 ≤ f i}) ∩ {f | ∑ i, f i = 1} := by
      ext f; simp [simplex]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [← hf.2]
    exact Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)

end GameTheory
