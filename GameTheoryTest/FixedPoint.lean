/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import GameTheory
import Mathlib.Analysis.Complex.Trigonometric

/-! Kuhn's lemma on small grids, and Brouwer's theorem: a use of it, and for each hypothesis a map
without fixed point that violates only this one. -/

namespace GameTheoryTest

open GameTheory GameTheory.FixedPoint Set

/-! ### Kuhn's lemma -/

/-- In dimension one the lemma says: a row of numbers with colour 0 at the left end and colour 1 at
the right end has two neighbours with different colours. -/
example (m : ℕ) (hm : 0 < m) (c : ℕ → Fin 2) (h0 : c 0 = 0) (h1 : c m = 1) :
    ∃ x < m, c x ≠ c (x + 1) := by
  obtain ⟨x, hx, σ, h⟩ := exists_rainbow (n := 1) hm (fun y => c (y 0))
    ⟨fun y _ j hj => by rw [Subsingleton.elim j 0] at hj ⊢; simp [hj, h0],
      fun y _ j hj => by rw [Subsingleton.elim j 0] at hj ⊢; simp [hj, h1]⟩
  refine ⟨x 0, hx 0, fun heq => ?_⟩
  have hc (k : Fin 2) : c (corner x σ k 0) = c (x 0) := by
    have h1 := le_corner x σ k 0
    have h2 := corner_le x σ k 0
    obtain h | h : corner x σ k 0 = x 0 ∨ corner x σ k 0 = x 0 + 1 := by omega
    · rw [h]
    · rw [h, heq]
  obtain ⟨k, hk⟩ := h 0
  obtain ⟨l, hl⟩ := h 1
  have hkl := (hc k).trans (hc l).symm
  beta_reduce at hk hl
  rw [hk, hl] at hkl
  exact absurd hkl (by decide)

/-- The colourings of the grid with side 2 in the plane that obey the rule at the border. At five of
the nine points the rule leaves one colour. At the four others one can choose. -/
def colouring (a b d : Bool) (e : Fin 3) (y : Fin 2 → ℕ) : Fin 3 :=
  match y 0, y 1 with
  | 0, 0 => 0
  | 1, 0 => if a then 0 else 1
  | 0, 1 => if b then 0 else 2
  | 2, 1 => if d then 1 else 2
  | 1, 1 => e
  | 2, 0 => 1
  | _, _ => 2

/-- They do obey the rule, so the hypothesis of the lemma can be satisfied. -/
theorem isKuhnColouring_colouring (a b d : Bool) (e : Fin 3) :
    IsKuhnColouring 2 (colouring a b d e) := by
  have key : ∀ (a b d : Bool) (e : Fin 3) (y : Fin 2 → Fin 3) (j : Fin 2),
      ((y j : ℕ) = 0 → colouring a b d e (fun j => y j) ≠ j.succ) ∧
        ((y j : ℕ) = 2 → j.succ ≤ colouring a b d e fun j => y j) := by
    decide +kernel
  exact ⟨fun y hy j => (key a b d e (fun j => ⟨y j, Nat.lt_succ_of_le (hy j)⟩) j).1,
    fun y hy j => (key a b d e (fun j => ⟨y j, Nat.lt_succ_of_le (hy j)⟩) j).2⟩

/-- The number of simplices with all three colours, among the eight of the grid with side 2. -/
def rainbows (c : (Fin 2 → ℕ) → Fin 3) : ℕ :=
  ((cubes 2 2 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 2)))).filter fun q =>
    ∀ a, ∃ k, c (corner q.1 q.2 k) = a).card

/-- The number is 1 or 3 for each of the 24 colourings, and both occur. -/
example : (∀ a b d e, rainbows (colouring a b d e) ∈ ({1, 3} : Finset ℕ)) ∧
    (∃ a b d e, rainbows (colouring a b d e) = 1) ∧
    ∃ a b d e, rainbows (colouring a b d e) = 3 := by
  decide +kernel

/-- Without the rule at the border the number can be even: here it is 0. -/
example : rainbows (fun _ => 0) = 0 := by decide +kernel

/-- Kuhn's “Cubical Sperner Lemma” in his own terms. He leaves the length of the chain open, and
here it has `n + 1` points. Each grid point has a vector of zeros and ones,
here written as `false` and `true`. Entry `j` is `false` where coordinate `j` is `0`, and `true`
where it is `m`. Then there is a strictly increasing chain of points in one unit cube on which every
entry takes both values. -/
example {n m : ℕ} (hm : 0 < m) (l : (Fin n → ℕ) → Fin n → Bool)
    (h0 : ∀ y, (∀ j, y j ≤ m) → ∀ j, y j = 0 → l y j = false)
    (h1 : ∀ y, (∀ j, y j ≤ m) → ∀ j, y j = m → l y j = true) :
    ∃ v : Fin (n + 1) → Fin n → ℕ, StrictMono v ∧ (∀ k j, v k j ≤ m) ∧
      (∀ k j, v k j ≤ v 0 j + 1) ∧ ∀ j, (∃ k, l (v k) j = false) ∧ ∃ k, l (v k) j = true := by
  -- the colour is the last entry that is `true`
  let c (y : Fin n → ℕ) : Fin (n + 1) := Finset.univ.sup fun j => if l y j then j.succ else 0
  have hle {y j} (h : l y j = true) : j.succ ≤ c y := by
    simpa [h] using Finset.le_sup (f := fun j => if l y j then j.succ else 0) (Finset.mem_univ j)
  have heq {y j} (h : c y = j.succ) : l y j = true := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
      fun j => if l y j then j.succ else (0 : Fin (n + 1))
    have hi := hi.symm.trans h
    split_ifs at hi with hl
    · rwa [← Fin.succ_injective _ hi]
    · exact absurd hi.symm (Fin.succ_ne_zero j)
  obtain ⟨x, hx, σ, hσ⟩ := exists_rainbow hm c
    ⟨fun y hy j hj h => by simpa [h0 y hy j hj] using heq h,
      fun y hy j hj => hle (h1 y hy j hj)⟩
  refine ⟨corner x σ, fun a b hab => Pi.lt_def.mpr ⟨fun j => ?_, ?_⟩,
    fun k j => (corner_le x σ k j).trans (hx j),
    fun k j => (corner_le x σ k j).trans (Nat.succ_le_succ (le_corner x σ 0 j)), fun j => ⟨?_, ?_⟩⟩
  · have hab : (a : ℕ) < b := hab
    exact Nat.add_le_add_left (by split_ifs <;> omega) _
  · have hab : (a : ℕ) < b := hab
    exact ⟨σ ⟨a, by omega⟩, by simp [corner, hab]⟩
  · obtain ⟨k, hk⟩ := hσ 0
    refine ⟨k, Bool.eq_false_iff.mpr fun h => ?_⟩
    have := hle h
    beta_reduce at hk
    rw [hk, Fin.le_zero_iff] at this
    exact Fin.succ_ne_zero j this
  · obtain ⟨k, hk⟩ := hσ j.succ
    exact ⟨k, heq hk⟩

/-! ### Brouwer's theorem -/

/-- The cosine has a fixed point between 0 and 1. -/
example : ∃ x ∈ Icc (0 : ℝ) 1, Real.cos x = x := by
  refine exists_fixedPoint (nonempty_Icc.mpr zero_le_one) isCompact_Icc (convex_Icc 0 1)
    Real.continuous_cos.continuousOn fun x hx => ⟨?_, Real.cos_le_one x⟩
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.two_le_pi])

/-- A use outside of game theory: every Markov chain on finitely many states has a stationary
distribution. -/
example {A : Type} [Fintype A] [Nonempty A] (P : A → A → ℝ) (hP : ∀ a, P a ∈ simplex A) :
    ∃ p ∈ simplex A, ∀ b, ∑ a, p a * P a b = p b := by
  obtain ⟨p, hp, h⟩ := exists_fixedPoint (f := fun p b => ∑ a, p a * P a b)
    (simplex_nonempty (m := A)) isCompact_simplex convex_simplex
    (by fun_prop : Continuous _).continuousOn fun p hp =>
      ⟨fun b => Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) ((hP a).1 b), by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (hP _).2, mul_one, hp.2]⟩
  exact ⟨p, hp, congrFun h⟩

/-- Not closed: on the interval without 0, halving has no fixed point. -/
example : (Ioc (0 : ℝ) 1).Nonempty ∧ Bornology.IsBounded (Ioc (0 : ℝ) 1) ∧
    Convex ℝ (Ioc (0 : ℝ) 1) ∧ Continuous (fun x : ℝ => x / 2) ∧
    MapsTo (fun x : ℝ => x / 2) (Ioc 0 1) (Ioc 0 1) ∧ ¬ ∃ x ∈ Ioc (0 : ℝ) 1, x / 2 = x := by
  refine ⟨⟨1, by simp⟩, Metric.isBounded_Ioc 0 1, convex_Ioc 0 1, by fun_prop,
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, ?_⟩
  rintro ⟨x, hx, h⟩
  linarith [hx.1]

/-- Not bounded: on the whole line, adding 1 has no fixed point. -/
example : IsClosed (univ : Set ℝ) ∧ Convex ℝ (univ : Set ℝ) ∧ Continuous (fun x : ℝ => x + 1) ∧
    ¬ ∃ x : ℝ, x + 1 = x :=
  ⟨isClosed_univ, convex_univ, by fun_prop, fun ⟨x, h⟩ => by linarith⟩

/-- Not convex: on two points, exchanging them has no fixed point. -/
example : ({-1, 1} : Set ℝ).Nonempty ∧ IsCompact ({-1, 1} : Set ℝ) ∧
    Continuous (fun x : ℝ => -x) ∧ MapsTo (fun x : ℝ => -x) {-1, 1} {-1, 1} ∧
    ¬ ∃ x ∈ ({-1, 1} : Set ℝ), -x = x := by
  refine ⟨⟨1, by simp⟩, (toFinite _).isCompact, continuous_neg, ?_, ?_⟩
  · rintro x (rfl | rfl) <;> simp
  · rintro ⟨x, rfl | rfl, h⟩ <;> norm_num at h

/-- Not continuous: 0 goes to 1, and everything else to 0. -/
example : MapsTo (fun x : ℝ => if x = 0 then 1 else 0) (Icc 0 1) (Icc 0 1) ∧
    ¬ ∃ x ∈ Icc (0 : ℝ) 1, (if x = 0 then 1 else 0 : ℝ) = x := by
  constructor
  · intro x _
    dsimp only
    split_ifs <;> simp
  · rintro ⟨x, -, h⟩
    split_ifs at h with h0
    · exact one_ne_zero (h.trans h0)
    · exact h0 h.symm

end GameTheoryTest
