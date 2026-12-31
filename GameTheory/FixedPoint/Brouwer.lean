/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.FixedPoint.Kuhn
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Brouwer's fixed point theorem

A continuous map of a nonempty compact convex set into itself has a fixed point, if the space has
finite dimension.

* `exists_fixedPoint_cube`: the theorem for the cube `[0, 1] ^ n`.
* `exists_fixedPoint`: the theorem for nonempty compact convex sets in a finite-dimensional
  Hausdorff real topological vector space, in particular in a normed space.
* `exists_retraction`: a nonempty complete convex set in a real inner product space is a retract of
  the space. The proof uses the map to the nearest point.

For the cube, the points of a grid are coloured by a coordinate that `f` does not increase. By
Kuhn's lemma there is a small cube in which every coordinate is not increased at one corner and not
decreased at another. So `f` moves the points there only a little. As the grid gets finer, the
least distance between `x` and `f x` must be zero. A general compact convex set is put into a cube,
and the cube is mapped back to it by the retraction.

Mathlib v4.37.1 has no fixed point theorem of this kind. Other proofs in Lean 4 are listed in the
README.

## References

* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Mathematische Annalen 71 (1911)
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM Journal of Research and Development 4
  (1960)
-/

@[expose] public section

namespace GameTheory.FixedPoint

open Set Finset Module

section Cube

variable {n : ℕ}

/-- The largest `j + 1` such that `P j` holds, or `0` if there is none. -/
private noncomputable def lastColour (P : Fin n → Prop) [DecidablePred P] : Fin (n + 1) :=
  univ.sup fun j => if P j then j.succ else 0

private theorem of_lastColour_eq_succ {P : Fin n → Prop} [DecidablePred P] {j : Fin n}
    (h : lastColour P = j.succ) : P j := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ ⟨j, Finset.mem_univ j⟩
    fun j => if P j then j.succ else (0 : Fin (n + 1))
  rw [lastColour, hi] at h
  split_ifs at h with hP
  · rwa [← Fin.succ_injective _ h]
  · exact absurd h.symm (Fin.succ_ne_zero j)

private theorem succ_le_lastColour {P : Fin n → Prop} [DecidablePred P] {j : Fin n} (h : P j) :
    j.succ ≤ lastColour P := by
  calc j.succ = if P j then j.succ else 0 := (ite_eq_left h).symm
    _ ≤ lastColour P := le_sup (f := fun j => if P j then j.succ else (0 : Fin (n + 1)))
      (Finset.mem_univ j)

/-- A continuous map of the cube into itself moves some point by at most `ε`. -/
private theorem exists_dist_le {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmaps : MapsTo f (Icc 0 1) (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Icc (0 : Fin n → ℝ) 1, dist (f x) x ≤ ε := by
  classical
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ (half_pos hε))
  obtain ⟨hmδ, hmε⟩ := lt_min_iff.mp hm
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [← Nat.cast_add_one] at hmδ hmε
  -- the grid points as points of the cube
  let pt (y : Fin n → ℕ) : Fin n → ℝ := fun j => y j / (m + 1 : ℕ)
  have hpt {y : Fin n → ℕ} (hy : ∀ j, y j ≤ m + 1) : pt y ∈ Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun j => div_nonneg (Nat.cast_nonneg _) hpos.le,
      fun j => (div_le_one hpos).mpr (Nat.cast_le.mpr (hy j))⟩
  let P (y : Fin n → ℕ) (j : Fin n) : Prop := y j ≠ 0 ∧ f (pt y) j ≤ pt y j
  have hc : IsKuhnColouring (m + 1) fun y => lastColour (P y) := by
    refine ⟨fun y _ j hj h => (of_lastColour_eq_succ h).1 hj, fun y hy j hj => ?_⟩
    refine succ_le_lastColour ⟨by omega, ((hmaps (hpt hy)).2 j).trans_eq ?_⟩
    simp only [pt, hj, Pi.one_apply]
    exact (div_self hpos.ne').symm
  obtain ⟨x, hx, σ, hσ⟩ := exists_rainbow m.succ_pos _ hc
  have hcorner (k : Fin (n + 1)) : pt (corner x σ k) ∈ Icc (0 : Fin n → ℝ) 1 :=
    hpt fun j => (corner_le x σ k j).trans (hx j)
  have hx' : pt x ∈ Icc (0 : Fin n → ℝ) 1 := hpt fun j => (hx j).le
  have hlow (k : Fin (n + 1)) (j : Fin n) : pt x j ≤ pt (corner x σ k) j :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_corner x σ k j)) hpos.le
  have hup (k : Fin (n + 1)) (j : Fin n) :
      pt (corner x σ k) j ≤ pt x j + 1 / (m + 1 : ℕ) := by
    simp only [pt, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast corner_le x σ k j) hpos.le
  have hclose (k : Fin (n + 1)) (j : Fin n) : |f (pt (corner x σ k)) j - f (pt x) j| < ε / 2 := by
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist _ _ j).trans_lt (hfδ _ (hcorner k) _ hx' ?_)
    refine (dist_pi_le_iff (by positivity)).mpr (fun j => ?_) |>.trans_lt hmδ
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hlow k j, hup k j, one_div_pos.mpr hpos]
  refine ⟨pt x, hx', (dist_pi_le_iff hε.le).mpr fun j => ?_⟩
  obtain ⟨k, hk⟩ := hσ j.succ
  obtain ⟨l, hl⟩ := hσ 0
  have hk' : f (pt (corner x σ k)) j ≤ pt (corner x σ k) j := (of_lastColour_eq_succ hk).2
  have hl' : pt (corner x σ l) j ≤ f (pt (corner x σ l)) j := by
    by_contra! hlt
    by_cases h0 : corner x σ l j = 0
    · have : pt (corner x σ l) j = 0 := by simp [pt, h0]
      exact absurd ((hmaps (hcorner l)).1 j) (by rw [Pi.zero_apply]; linarith)
    · have := succ_le_lastColour (P := P (corner x σ l)) ⟨h0, hlt.le⟩
      beta_reduce at hl
      rw [hl, Fin.le_zero_iff] at this
      exact Fin.succ_ne_zero j this
  rw [Real.dist_eq, abs_le]
  constructor <;>
    linarith [abs_lt.mp (hclose k j), abs_lt.mp (hclose l j), hlow l j, hup k j]

/-- **Brouwer's fixed point theorem for the cube** `[0, 1] ^ n`. -/
theorem exists_fixedPoint_cube {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmaps : MapsTo f (Icc 0 1) (Icc 0 1)) : ∃ x ∈ Icc (0 : Fin n → ℝ) 1, f x = x := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one : (Icc (0 : Fin n → ℝ) 1).Nonempty)
    (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_id))
  refine ⟨x, hx, ?_⟩
  by_contra hne
  have hpos : 0 < dist (f x) x := dist_pos.mpr hne
  obtain ⟨y, hy, hle⟩ := exists_dist_le hf hmaps (half_pos hpos)
  have : dist (f x) x ≤ dist (f y) y := isMinOn_iff.mp hmin y hy
  linarith

end Cube

/-- A nonempty complete convex set in a real inner product space is a retract of the space: some
continuous map sends the space into the set and fixes the points of the set. The proof takes the map
to the nearest point. -/
theorem exists_retraction {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}
    (hne : K.Nonempty) (hK : IsComplete K) (hconv : Convex ℝ K) :
    ∃ ρ : F → F, Continuous ρ ∧ (∀ x, ρ x ∈ K) ∧ ∀ x ∈ K, ρ x = x := by
  choose ρ hρ hmin using exists_norm_eq_iInf_of_complete_convex hne hK hconv
  have hin (u w : F) (hw : w ∈ K) : inner ℝ (u - ρ u) (w - ρ u) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hρ u)).mp (hmin u) w hw
  refine ⟨ρ, ?_, hρ, fun x hx => ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h : ‖ρ u - ρ v‖ * ‖ρ u - ρ v‖ ≤ ‖u - v‖ * ‖ρ u - ρ v‖ := by
      refine le_trans ?_ (real_inner_le_norm (u - v) (ρ u - ρ v))
      rw [← real_inner_self_eq_norm_mul_norm]
      have h1 := hin u (ρ v) (hρ v)
      have h2 := hin v (ρ u) (hρ u)
      rw [← neg_sub (ρ u) (ρ v), inner_neg_right] at h1
      have h3 : inner ℝ (u - v) (ρ u - ρ v) - inner ℝ (ρ u - ρ v) (ρ u - ρ v) =
          inner ℝ (u - ρ u) (ρ u - ρ v) - inner ℝ (v - ρ v) (ρ u - ρ v) := by
        rw [← inner_sub_left, ← inner_sub_left]
        congr 1
        abel
      linarith
    rcases (norm_nonneg (ρ u - ρ v)).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h h0
  · have h := hin x x hx
    rwa [real_inner_self_nonpos, sub_eq_zero, eq_comm] at h

/-- Brouwer's theorem in Euclidean space. -/
private theorem exists_fixedPoint_euclidean {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨ρ, hρ, hρK, hfix⟩ := exists_retraction hne hK.isComplete hconv
  obtain ⟨r, hr, hKr⟩ : ∃ r > 0, ∀ x ∈ K, ∀ i, |x i| ≤ r := by
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    exact ⟨max r 1, by positivity, fun x hx i =>
      ((PiLp.norm_apply_le x i).trans (hr x hx)).trans (le_max_left _ _)⟩
  -- the cube `[0, 1] ^ n` is scaled to `[-r, r] ^ n`
  let φ (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => 2 * r * u i - r
  have hφ : Continuous φ := by fun_prop
  let g (u : Fin n → ℝ) : Fin n → ℝ := fun i => (f (ρ (φ u)) i + r) / (2 * r)
  have hg : Continuous g := by
    have h : Continuous fun u => f (ρ (φ u)) :=
      hf.comp_continuous (hρ.comp hφ) fun u => hρK _
    exact continuous_pi fun i =>
      (((EuclideanSpace.proj i).continuous.comp h).add continuous_const).div_const _
  have hgmaps : MapsTo g (Icc 0 1) (Icc 0 1) := fun u _ => by
    have h (i : Fin n) := abs_le.mp (hKr _ (hmaps (hρK (φ u))) i)
    refine ⟨fun i => div_nonneg ?_ (by positivity), fun i => (div_le_one (by positivity)).mpr ?_⟩
    · linarith [(h i).1]
    · linarith [(h i).2]
  obtain ⟨u, -, hu⟩ := exists_fixedPoint_cube hg.continuousOn hgmaps
  have hfu : f (ρ (φ u)) = φ u := by
    ext i
    have := congrFun hu i
    simp only [g, div_eq_iff (by positivity : (2 * r) ≠ 0)] at this
    simp only [φ]
    linarith
  have hmem : φ u ∈ K := hfu ▸ hmaps (hρK _)
  exact ⟨φ u, hmem, by rw [hfix _ hmem] at hfu; exact hfu⟩

/-- **Brouwer's fixed point theorem.** Let `K` be a nonempty compact convex set in a Hausdorff real
topological vector space of finite dimension, for example in a normed space. A map that is
continuous on `K` and maps `K` into itself has a fixed point in `K`. -/
theorem exists_fixedPoint {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] {K : Set E}
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K) {f : E → E}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  have he : Convex ℝ (e '' K) := hconv.linear_image e.toLinearEquiv.toLinearMap
  have hcont : ContinuousOn (e ∘ f ∘ e.symm) (e '' K) := by
    refine e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hmaps' : MapsTo (e ∘ f ∘ e.symm) (e '' K) (e '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hmaps hx, by simp⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    exists_fixedPoint_euclidean (hne.image e) (hK.image e.continuous) he hcont hmaps'
  exact ⟨x, hx, by simpa using h⟩

end GameTheory.FixedPoint
