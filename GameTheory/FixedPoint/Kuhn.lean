/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Kuhn's lemma: Sperner's lemma on a cubical grid

The points of `ℕ ^ n` whose coordinates are at most `m` form a grid. A unit cube of the grid is cut
into `n!` simplices, one for each order in which one can walk along the edges from the lowest corner
`x` to the highest one. The corners of such a simplex are the `n + 1` points of the walk.

Each grid point gets one of the colours `0, …, n`. The rule at the border is:

* where coordinate `j` is `0`, colour `j + 1` is not used;
* where coordinate `j` is `m`, only the colours from `j + 1` on are used.

`kuhn_parity` says that then the number of simplices with all `n + 1` colours is odd. So there is
one, which is `exists_rainbow`.

Kuhn states his “Cubical Sperner Lemma” with a vector of zeros and ones at each grid point: entry
`j` is zero where coordinate `j` is `0`, and one where it is `m`. For the proof he passes to one
colour for each point, the number of zeros at the start of the vector, and shows in his “Strong
Cubical Sperner Lemma” that the number of simplices with all colours is odd. The statement here
starts with the colours. The rule above is what Kuhn's colours satisfy, if coordinates and colours
are numbered backwards.

The proof counts the facets that have all colours except `0`, modulo 2. A simplex with all colours
has one of them, and every other simplex has none or two. A facet inside of the grid belongs to two
simplices. The facets on the border that count all lie in the face where coordinate `0` is `m`, and
there they are the simplices with all colours of a grid of dimension one less.

## References

* E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes*, Abhandlungen aus
  dem Mathematischen Seminar der Universität Hamburg 6 (1928)
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM Journal of Research and Development 4
  (1960)
-/

@[expose] public section

namespace GameTheory.FixedPoint

open Equiv Equiv.Perm Finset

variable {n m : ℕ}

/-- The corner `k` of the simplex that belongs to the lowest corner `x` and the order `σ`: from `x`
one has made a step in each of the directions `σ 0, …, σ (k - 1)`. -/
def corner (x : Fin n → ℕ) (σ : Perm (Fin n)) (k : Fin (n + 1)) : Fin n → ℕ :=
  fun j => x j + if (σ.symm j : ℕ) < k then 1 else 0

theorem le_corner (x : Fin n → ℕ) (σ : Perm (Fin n)) (k : Fin (n + 1)) (j : Fin n) :
    x j ≤ corner x σ k j := Nat.le_add_right _ _

theorem corner_le (x : Fin n → ℕ) (σ : Perm (Fin n)) (k : Fin (n + 1)) (j : Fin n) :
    corner x σ k j ≤ x j + 1 := by
  unfold corner; split <;> simp

/-- The lowest corners of the unit cubes in the grid with side `m`. -/
def cubes (n m : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range m

@[simp] theorem mem_cubes {x : Fin n → ℕ} : x ∈ cubes n m ↔ ∀ j, x j < m := by simp [cubes]

/-- A colouring of the grid with side `m` that obeys the rule at the border. -/
structure IsKuhnColouring (m : ℕ) (c : (Fin n → ℕ) → Fin (n + 1)) : Prop where
  /-- Where coordinate `j` is `0`, colour `j + 1` is not used. -/
  ne_of_eq_zero : ∀ y, (∀ j, y j ≤ m) → ∀ j, y j = 0 → c y ≠ j.succ
  /-- Where coordinate `j` is `m`, only the colours from `j + 1` on are used. -/
  le_of_eq : ∀ y, (∀ j, y j ≤ m) → ∀ j, y j = m → j.succ ≤ c y

/-- Among `n + 2` colours from `0, …, n + 1`, look for the places that one can leave out so that all
colours except `0` remain. Their number is odd iff all `n + 2` colours occur. -/
theorem sum_facets (t : Fin (n + 2) → Fin (n + 2)) :
    ∑ i : Fin (n + 2), (if ∀ c : Fin (n + 1), ∃ k, t (i.succAbove k) = c.succ then 1 else 0 :
      ZMod 2) = if Function.Surjective t then 1 else 0 := by
  rw [sum_boole]
  split_ifs with ht
  · have hinj := Finite.injective_iff_surjective.mpr ht
    obtain ⟨i₀, hi₀⟩ := ht 0
    have : ({i | ∀ c : Fin (n + 1), ∃ k, t (i.succAbove k) = c.succ} : Finset (Fin (n + 2))) =
        {i₀} := by
      ext i
      simp only [mem_filter_univ, mem_singleton]
      constructor
      · intro h
        by_contra hne
        obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr
          (fun h0 => hne (hinj (h0.trans hi₀.symm)) : t i ≠ 0)
        obtain ⟨k, hk⟩ := h c
        exact Fin.succAbove_ne i k (hinj (hk.trans hc))
      · rintro rfl c
        obtain ⟨a, ha⟩ := ht c.succ
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq
          (fun h => Fin.succ_ne_zero c (by rw [← ha, h, hi₀]) : a ≠ i)
        exact ⟨k, ha⟩
    simp [this]
  · -- If one place can be left out, then its colour occurs at exactly one other place.
    by_cases hex : ∃ i : Fin (n + 2), ∀ c : Fin (n + 1), ∃ k, t (i.succAbove k) = c.succ
    · obtain ⟨i, hi⟩ := hex
      have hsucc : ∀ c : Fin (n + 1), ∃ a ≠ i, t a = c.succ := fun c =>
        let ⟨k, hk⟩ := hi c; ⟨_, Fin.succAbove_ne i k, hk⟩
      have h0 : t i ≠ 0 := fun h0 => ht fun c => by
        refine c.cases ⟨i, h0⟩ fun c => ?_
        obtain ⟨a, -, ha⟩ := hsucc c
        exact ⟨a, ha⟩
      obtain ⟨c₀, hc₀⟩ := Fin.exists_succ_eq.mpr h0
      obtain ⟨i', hne, hi'⟩ := hsucc c₀
      choose g hg using hi
      have hginj : Function.Injective g := fun a b hab =>
        Fin.succ_injective _ (by rw [← hg a, ← hg b, hab])
      have hgsurj := Finite.injective_iff_surjective.mp hginj
      -- away from `i`, no colour occurs twice
      have huniq : ∀ a b, a ≠ i → b ≠ i → t a = t b → a = b := by
        intro a b ha hb hab
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
        obtain ⟨c, rfl⟩ := hgsurj k
        obtain ⟨d, rfl⟩ := hgsurj l
        rw [hg, hg] at hab
        rw [Fin.succ_injective _ hab]
      have : ({i | ∀ c : Fin (n + 1), ∃ k, t (i.succAbove k) = c.succ} : Finset (Fin (n + 2))) =
          {i, i'} := by
        ext a
        simp only [mem_filter_univ, mem_insert, mem_singleton]
        constructor
        · intro h
          by_contra! hcon
          obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), c.succ = t a := by
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hcon.1
            obtain ⟨c, rfl⟩ := hgsurj k
            exact ⟨c, (hg c).symm⟩
          obtain ⟨k, hk⟩ := h c
          rw [hc] at hk
          have hki : a.succAbove k = i := by
            by_contra hki
            exact Fin.succAbove_ne a k (huniq _ _ hki hcon.1 hk)
          rw [hki, ← hc₀, ← hi'] at hk
          exact hcon.2 (huniq _ _ hne hcon.1 hk).symm
        · rintro (rfl | rfl)
          · exact fun c => ⟨g c, hg c⟩
          · intro c
            by_cases hcc : c = c₀
            · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne.symm
              exact ⟨k, by rw [hk, hcc, hc₀]⟩
            · obtain ⟨b, hb, hbc⟩ := hsucc c
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := b) (y := a) (by
                rintro rfl
                exact hcc (Fin.succ_injective _ (hbc.symm.trans hi')))
              exact ⟨k, hbc⟩
      rw [this, card_pair hne.symm]
      rfl
    · push Not at hex
      rw [filter_eq_empty_iff.mpr]
      · simp
      · intro i _ h
        obtain ⟨c, hc⟩ := hex i
        obtain ⟨k, hk⟩ := h c
        exact hc k hk

/-- Leaving out a corner in the middle gives the same facet for two orders that differ by the swap
of two neighbouring steps. -/
theorem corner_swap (x : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (j : Fin n)
    {k : Fin (n + 2)} (hk : k ≠ j.succ.castSucc) :
    corner x (σ * swap j.castSucc j.succ) k = corner x σ k := by
  funext l
  have hk' : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
  have : (σ * swap j.castSucc j.succ).symm l = swap j.castSucc j.succ (σ.symm l) := by
    simp [← Perm.inv_def]
  simp only [corner, this]
  congr 1
  refine if_congr ?_ rfl rfl
  rcases eq_or_ne (σ.symm l) j.castSucc with h | h
  · rw [h, swap_apply_left]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
  rcases eq_or_ne (σ.symm l) j.succ with h' | h'
  · rw [h', swap_apply_right]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
  · rw [swap_apply_of_ne_of_ne h h']

/-- Leaving out the lowest corner of a simplex gives the same facet as leaving out the highest
corner of a simplex in the next cube. -/
theorem corner_rotate (x : Fin (n + 1) → ℕ) (σ : Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    corner (x + Pi.single (σ 0) 1) (σ * finRotate (n + 1)) k.castSucc = corner x σ k.succ := by
  funext l
  obtain ⟨p, rfl⟩ := σ.surjective l
  have hs : (σ * finRotate (n + 1)).symm (σ p) = (finRotate (n + 1)).symm p := by
    rw [symm_apply_eq, Perm.mul_apply, apply_symm_apply]
  simp only [corner, hs, symm_apply_apply, Pi.add_apply]
  refine p.cases ?_ fun q => ?_
  · have : (finRotate (n + 1)).symm 0 = Fin.last n := by
      rw [symm_apply_eq, finRotate_last]
    simp [this, Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.isLt)]
  · have : (finRotate (n + 1)).symm q.succ = q.castSucc := by
      rw [symm_apply_eq]; ext; rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last q).ne]; simp
    have hne : σ q.succ ≠ σ 0 := fun h => Fin.succ_ne_zero q (σ.injective h)
    simp [this]

/-- For a function `g` of the facets, with values modulo 2, the sum over all facets of all simplices
is the sum over the facets on the border: the lowest corner is left out at the upper side of the
grid, or the highest corner at the lower side. -/
theorem sum_border (g : (Fin (n + 1) → Fin (n + 1) → ℕ) → ZMod 2) :
    ∑ q ∈ cubes (n + 1) m ×ˢ (univ : Finset (Perm (Fin (n + 1)))),
        ∑ i : Fin (n + 2), g (fun k => corner q.1 q.2 (i.succAbove k)) =
      ∑ q ∈ cubes (n + 1) m ×ˢ (univ : Finset (Perm (Fin (n + 1)))) with q.1 (q.2 0) + 1 = m,
        g (fun k => corner q.1 q.2 k.succ) +
      ∑ q ∈ cubes (n + 1) m ×ˢ (univ : Finset (Perm (Fin (n + 1)))) with
        q.1 (q.2 (Fin.last n)) = 0, g (fun k => corner q.1 q.2 k.castSucc) := by
  set Q := cubes (n + 1) m ×ˢ (univ : Finset (Perm (Fin (n + 1))))
  -- facets inside of a cube
  have hmid (j : Fin n) :
      ∑ q ∈ Q, g (fun k => corner q.1 q.2 (j.succ.castSucc.succAbove k)) = 0 := by
    refine sum_involution (fun q _ => (q.1, q.2 * swap j.castSucc j.succ)) ?_ ?_ ?_ ?_
    · intro q _
      simp only [corner_swap _ _ _ (Fin.succAbove_ne _ _)]
      exact CharTwo.add_self_eq_zero _
    · intro q _ _ h
      have h2 : q.2 * swap j.castSucc j.succ = q.2 := congrArg Prod.snd h
      rw [mul_eq_left, swap_eq_one_iff] at h2
      exact (Fin.castSucc_lt_succ (i := j)).ne h2
    · intro q hq; simpa [Q] using hq
    · intro q _; ext1 <;> simp [mul_assoc]
  -- facets between two cubes
  have hside :
      ∑ q ∈ Q with ¬ q.1 (q.2 0) + 1 = m, g (fun k => corner q.1 q.2 k.succ) =
      ∑ q ∈ Q with ¬ q.1 (q.2 (Fin.last n)) = 0, g (fun k => corner q.1 q.2 k.castSucc) := by
    have hrot (σ : Perm (Fin (n + 1))) : (σ * finRotate (n + 1)) (Fin.last n) = σ 0 := by
      rw [Perm.mul_apply, finRotate_last]
    have hrot' (σ : Perm (Fin (n + 1))) : (σ * (finRotate (n + 1))⁻¹) 0 = σ (Fin.last n) := by
      rw [Perm.mul_apply, Perm.inv_def, (symm_apply_eq _).mpr (finRotate_last (n := n)).symm]
    refine sum_nbij' (fun q => (q.1 + Pi.single (q.2 0) 1, q.2 * finRotate (n + 1)))
      (fun q => (q.1 - Pi.single (q.2 (Fin.last n)) 1, q.2 * (finRotate (n + 1))⁻¹)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, σ⟩ hq
      simp only [Q, mem_filter, mem_product, mem_cubes, mem_univ, and_true] at hq ⊢
      refine ⟨fun j => ?_, ?_⟩
      · rcases eq_or_ne j (σ 0) with rfl | hj
        · have := hq.1 (σ 0); have := hq.2
          simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simpa [Pi.single_eq_of_ne hj] using hq.1 j
      · rw [hrot]; simp
    · rintro ⟨x, σ⟩ hq
      simp only [Q, mem_filter, mem_product, mem_cubes, mem_univ, and_true] at hq ⊢
      refine ⟨fun j => (Nat.sub_le _ _).trans_lt (hq.1 j), ?_⟩
      rw [hrot']
      have := hq.1 (σ (Fin.last n)); have := hq.2
      simp only [Pi.sub_apply, Pi.single_eq_same]; omega
    · rintro ⟨x, σ⟩ hq
      ext1
      · simp only [hrot]; funext j; simp
      · simp
    · rintro ⟨x, σ⟩ hq
      simp only [Q, mem_filter, mem_product, mem_cubes, mem_univ, and_true] at hq
      ext1
      · simp only [hrot']
        funext j
        rcases eq_or_ne j (σ (Fin.last n)) with rfl | hj
        · simpa using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq.2)
        · simp [Pi.single_eq_of_ne hj]
      · simp
    · rintro ⟨x, σ⟩ -
      simp only [corner_rotate]
  rw [sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, hmid, sum_const_zero, zero_add, Fin.succAbove_zero, Fin.succ_last,
    Fin.succAbove_last]
  rw [← sum_filter_add_sum_filter_not Q (fun q => q.1 (q.2 0) + 1 = m),
    ← sum_filter_add_sum_filter_not Q (fun q => q.1 (q.2 (Fin.last n)) = 0), hside]
  rw [add_assoc, add_left_comm (∑ q ∈ Q with ¬ _, _), CharTwo.add_self_eq_zero, add_zero]

/-- In the face where coordinate `0` is `m`, the facets are the simplices of a grid of dimension one
less. -/
theorem corner_cons (hm : 0 < m) (x : Fin n → ℕ) (σ : Perm (Fin n)) (k : Fin (n + 1)) :
    corner (Fin.cons (m - 1) x : Fin (n + 1) → ℕ) (decomposeFin.symm (0, σ)) k.succ =
      Fin.cons m (corner x σ k) := by
  funext l
  refine l.cases ?_ fun j => ?_
  · have : (decomposeFin.symm (0, σ)).symm 0 = 0 := by
      rw [symm_apply_eq, decomposeFin_symm_apply_zero]
    simp only [corner, this, Fin.cons_zero, Fin.val_zero, Fin.val_succ, Nat.succ_pos, ite_true]
    omega
  · have : (decomposeFin.symm (0, σ)).symm j.succ = (σ.symm j).succ := by
      rw [symm_apply_eq, decomposeFin_symm_apply_succ]; simp
    simp [corner, this]

/-- **Kuhn's lemma**, with parity. If the colours obey the rule at the border, then the number of
simplices with all colours is odd. -/
theorem kuhn_parity (hm : 0 < m) (c : (Fin n → ℕ) → Fin (n + 1)) (hc : IsKuhnColouring m c) :
    Odd (#{q ∈ cubes n m ×ˢ (univ : Finset (Perm (Fin n))) |
      Function.Surjective fun k => c (corner q.1 q.2 k)}) := by
  rw [← ZMod.natCast_eq_one_iff_odd, ← sum_boole]
  induction n with
  | zero =>
    have (q : (Fin 0 → ℕ) × Perm (Fin 0)) : Function.Surjective fun k => c (corner q.1 q.2 k) :=
      fun a => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    simp [this, cubes]
  | succ n ih =>
    let c' : (Fin n → ℕ) → Fin (n + 1) := fun y =>
      if h : c (Fin.cons m y) = 0 then 0 else (c (Fin.cons m y)).pred h
    have hgrid {y : Fin n → ℕ} (hy : ∀ j, y j ≤ m) (j : Fin (n + 1)) :
        (Fin.cons m y : Fin (n + 1) → ℕ) j ≤ m := j.cases le_rfl hy
    have hc'succ {y : Fin n → ℕ} (hy : ∀ j, y j ≤ m) : (c' y).succ = c (Fin.cons m y) := by
      have h : c (Fin.cons m y) ≠ 0 := fun h => by
        have := hc.le_of_eq _ (hgrid hy) 0 rfl
        rw [h] at this
        exact absurd this (by simp)
      simp [c', h]
    have hc' : IsKuhnColouring m c' := by
      refine ⟨fun y hy j hj h => ?_, fun y hy j hj => ?_⟩
      · exact hc.ne_of_eq_zero _ (hgrid hy) j.succ hj (by rw [← hc'succ hy, h])
      · have := hc.le_of_eq _ (hgrid hy) j.succ hj
        rwa [← hc'succ hy, Fin.succ_le_succ_iff] at this
    have hcorner {x : Fin (n + 1) → ℕ} (hx : ∀ j, x j < m) (σ k j) : corner x σ k j ≤ m :=
      (corner_le x σ k j).trans (hx j)
    simp only [← sum_facets]
    rw [sum_border (m := m) fun f => if ∀ a : Fin (n + 1), ∃ k, c (f k) = a.succ then 1 else 0]
    beta_reduce
    -- at the lower side a colour is missing
    have hlow : ∑ q ∈ cubes (n + 1) m ×ˢ (univ : Finset (Perm (Fin (n + 1)))) with
        q.1 (q.2 (Fin.last n)) = 0, (if ∀ a : Fin (n + 1), ∃ k : Fin (n + 1),
          c (corner q.1 q.2 k.castSucc) = a.succ then 1 else 0 : ZMod 2) = 0 := by
      refine sum_eq_zero ?_
      rintro ⟨x, σ⟩ hq
      simp only [mem_filter, mem_product, mem_cubes, mem_univ, and_true] at hq
      refine ite_eq_right fun h => ?_
      obtain ⟨k, hk⟩ := h (σ (Fin.last n))
      refine hc.ne_of_eq_zero _ (hcorner hq.1 σ _) (σ (Fin.last n)) ?_ hk
      simp [corner, hq.2, Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.isLt)]
    rw [hlow, add_zero]
    refine Eq.trans (Eq.symm ?_) (ih c' hc')
    refine sum_of_injOn
      (fun q => ((Fin.cons (m - 1) q.1 : Fin (n + 1) → ℕ), decomposeFin.symm (0, q.2))) ?_ ?_ ?_ ?_
    · rintro ⟨x, σ⟩ - ⟨x', σ'⟩ - h
      simp only [Prod.mk.injEq, Fin.cons_inj, true_and, EmbeddingLike.apply_eq_iff_eq] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨x, σ⟩ hq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_cubes, mem_univ, and_true, coe_filter,
        mem_product, Set.mem_ofPred_eq] at hq ⊢
      refine ⟨fun j => j.cases (by simpa using hm) (by simpa using hq), ?_⟩
      rw [decomposeFin_symm_apply_zero, Fin.cons_zero]
      omega
    · -- at the upper side of another coordinate colour 1 is missing
      rintro ⟨x, σ⟩ hq hnot
      simp only [mem_filter, mem_product, mem_cubes, mem_univ, and_true] at hq
      refine ite_eq_right fun h => ?_
      have hσ : σ 0 = 0 := by
        by_contra hσ
        obtain ⟨k, hk⟩ := h 0
        have := hc.le_of_eq _ (hcorner hq.1 σ k.succ) (σ 0) (by simp [corner, hq.2])
        rw [hk, Fin.succ_le_succ_iff, Fin.le_zero_iff] at this
        exact hσ this
      refine hnot ⟨(Fin.tail x, (decomposeFin σ).2), ?_, ?_⟩
      · simpa [Fin.tail] using fun j => hq.1 (Fin.succ j)
      · have h1 : (decomposeFin σ).1 = 0 := by
          have := decomposeFin_symm_apply_zero (decomposeFin σ).1 (decomposeFin σ).2
          rwa [Prod.mk.eta, symm_apply_apply, hσ, eq_comm] at this
        have h2 : x 0 = m - 1 := by have := hq.2; rw [hσ] at this; omega
        ext1
        · simp only [← h2]; exact Fin.cons_self_tail x
        · simp only [← h1]; exact decomposeFin.symm_apply_apply σ
    · rintro ⟨x, σ⟩ hq
      simp only [mem_product, mem_cubes, mem_univ, and_true] at hq
      refine if_congr ?_ rfl rfl
      simp only [corner_cons hm]
      refine forall_congr' fun a => exists_congr fun k => ?_
      rw [← hc'succ fun j => (corner_le x σ k j).trans (hq j), Fin.succ_inj]

/-- If the colours obey the rule at the border, then some simplex has all colours. In particular all
colours occur at corners of one unit cube. -/
theorem exists_rainbow (hm : 0 < m) (c : (Fin n → ℕ) → Fin (n + 1)) (hc : IsKuhnColouring m c) :
    ∃ x : Fin n → ℕ, (∀ j, x j < m) ∧ ∃ σ : Perm (Fin n),
      Function.Surjective fun k => c (corner x σ k) := by
  obtain ⟨⟨x, σ⟩, hq⟩ := card_pos.mp (kuhn_parity hm c hc).pos
  simp only [mem_filter, mem_product, mem_cubes, mem_univ, and_true] at hq
  exact ⟨x, hq.1, σ, hq.2⟩

end GameTheory.FixedPoint
