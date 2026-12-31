/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Order
public import Mathlib.Logic.Relation
public import Mathlib.Order.OrderIsoNat

/-!
# Potential games and congestion games

A potential is one function on the profiles that all players improve together when one of them
improves alone. Following Monderer and Shapley there are three strengths of this: exact, ordinal and
generalised ordinal potentials.

* `Game.exists_isNash_of_potential`: a finite game with a generalised ordinal potential has an
  equilibrium in pure strategies.
* `Game.finiteImprovement_iff`: a finite game has a generalised ordinal potential iff every
  improvement path is finite (Monderer and Shapley, Lemma 2.5).
* `Congestion.isExactPotential`: Rosenthal's theorem, every congestion game has an exact potential.

## References

* D. Monderer and L. S. Shapley, *Potential games*, Games and Economic Behavior 14 (1996)
* R. W. Rosenthal, *A class of games possessing pure-strategy Nash equilibria*, International
  Journal of Game Theory 2 (1973)
-/

@[expose] public section

namespace GameTheory

open Function Relation

variable {N : Type*} [DecidableEq N] {S : N → Type*} {R : Type*}

namespace Game

section Defs

/-- An exact potential: if one player changes the strategy, the potential changes by the same amount
as the payoff of that player. -/
def IsExactPotential [AddGroup R] (G : Game N S R) (P : (∀ i, S i) → R) : Prop :=
  ∀ s i a, G.payoff i (update s i a) - G.payoff i s = P (update s i a) - P s

variable [Preorder R] {Q : Type*} [Preorder Q] (G : Game N S R)

/-- An ordinal potential: a change by one player raises the payoff of that player iff it raises the
potential. -/
def IsOrdinalPotential (P : (∀ i, S i) → Q) : Prop :=
  ∀ s i a, G.payoff i s < G.payoff i (update s i a) ↔ P s < P (update s i a)

/-- A generalised ordinal potential: a change by one player that raises the payoff of that player
raises the potential. -/
def IsGeneralizedOrdinalPotential (P : (∀ i, S i) → Q) : Prop :=
  ∀ s i a, G.payoff i s < G.payoff i (update s i a) → P s < P (update s i a)

/-- A step of an improvement path from `s` to `t`: one player changes the strategy and gains. -/
def Improves (s t : ∀ i, S i) : Prop :=
  ∃ i a, t = update s i a ∧ G.payoff i s < G.payoff i t

/-- The finite improvement property: there is no infinite improvement path. -/
def FiniteImprovement : Prop :=
  ¬ ∃ path : ℕ → ∀ i, S i, ∀ n, G.Improves (path n) (path (n + 1))

end Defs

variable {G : Game N S R}

/-- An exact potential is an ordinal potential. -/
theorem IsExactPotential.isOrdinalPotential [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {P : (∀ i, S i) → R} (h : G.IsExactPotential P) :
    G.IsOrdinalPotential P := fun s i a => by
  rw [← sub_pos, h s i a, sub_pos]

section Preorder

variable [Preorder R] {Q : Type*} [Preorder Q] {P : (∀ i, S i) → Q}

/-- An ordinal potential is a generalised ordinal potential. -/
theorem IsOrdinalPotential.isGeneralizedOrdinalPotential (h : G.IsOrdinalPotential P) :
    G.IsGeneralizedOrdinalPotential P := fun s i a => (h s i a).mp

/-- There is no infinite improvement path iff the reverse of the improvement relation is
well-founded. -/
theorem finiteImprovement_iff_wellFounded :
    G.FiniteImprovement ↔ WellFounded (Function.swap G.Improves) := by
  rw [wellFounded_iff_isEmpty_descending_chain, FiniteImprovement, not_exists, isEmpty_subtype]

/-- **Monderer and Shapley**: a finite game has a generalised ordinal potential iff every
improvement path is finite. The potential can be chosen with values in `ℕ`. -/
theorem finiteImprovement_iff [Finite (∀ i, S i)] :
    G.FiniteImprovement ↔ ∃ P : (∀ i, S i) → ℕ, G.IsGeneralizedOrdinalPotential P := by
  classical
  have := Fintype.ofFinite (∀ i, S i)
  constructor
  · intro h
    have hwf := finiteImprovement_iff_wellFounded.mp h
    -- the potential of `s` is the number of profiles from which improvements lead to `s`
    let below (s : ∀ i, S i) : Finset (∀ i, S i) := {t | TransGen G.Improves t s}
    refine ⟨fun s => (below s).card, fun s i a hlt => Finset.card_lt_card ?_⟩
    have hst : G.Improves s (update s i a) := ⟨i, a, rfl, hlt⟩
    refine Finset.ssubset_iff_of_subset (fun t ht => ?_) |>.mpr ⟨s, ?_, ?_⟩
    · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht.tail hst
    · simpa [below] using TransGen.single hst
    · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hss
      exact hwf.transGen.irrefl.irrefl s (transGen_swap.mpr hss)
  · rintro ⟨P, hP⟩ ⟨path, hpath⟩
    have hmono : StrictMono (P ∘ path) := strictMono_nat_of_lt_succ fun n => by
      obtain ⟨i, a, ht, hlt⟩ := hpath n
      rw [ht] at hlt
      simpa [ht] using hP _ i a hlt
    exact not_injective_infinite_finite path hmono.injective.of_comp

end Preorder

section LinearOrder

variable [LinearOrder R] {Q : Type*} [Preorder Q] {P : (∀ i, S i) → Q}

/-- A profile is an equilibrium iff no step of an improvement path starts at it. -/
theorem isNash_iff_forall_not_improves {s : ∀ i, S i} :
    G.IsNash s ↔ ∀ t, ¬ G.Improves s t := by
  constructor
  · rintro h t ⟨i, a, rfl, hlt⟩
    exact (h i a).not_gt hlt
  · exact fun h i a => le_of_not_gt fun hlt => h _ ⟨i, a, rfl, hlt⟩

/-- A profile at which a generalised ordinal potential is maximal is an equilibrium. -/
theorem IsGeneralizedOrdinalPotential.isNash (h : G.IsGeneralizedOrdinalPotential P)
    {s : ∀ i, S i} (hs : ∀ t, ¬ P s < P t) : G.IsNash s :=
  fun i a => le_of_not_gt fun hlt => hs _ (h s i a hlt)

/-- **A finite potential game has an equilibrium in pure strategies.** A generalised ordinal
potential is enough. -/
theorem exists_isNash_of_potential [Finite (∀ i, S i)] [Nonempty (∀ i, S i)]
    (h : G.IsGeneralizedOrdinalPotential P) : ∃ s, G.IsNash s := by
  obtain ⟨s, -, hs⟩ := Set.finite_univ.exists_maximalFor P _ Set.univ_nonempty
  exact ⟨s, h.isNash fun t ht => (ht.trans_le (hs (Set.mem_univ t) ht.le)).false⟩

/-- From every profile of a game with the finite improvement property, improvements lead to an
equilibrium. -/
theorem FiniteImprovement.exists_isNash (h : G.FiniteImprovement) (s : ∀ i, S i) :
    ∃ t, ReflTransGen G.Improves s t ∧ G.IsNash t := by
  induction s using (finiteImprovement_iff_wellFounded.mp h).induction with
  | _ s ih =>
    by_cases hs : G.IsNash s
    · exact ⟨s, .refl, hs⟩
    · rw [isNash_iff_forall_not_improves] at hs
      push Not at hs
      obtain ⟨t, ht⟩ := hs
      obtain ⟨u, hu, hn⟩ := ih t ht
      exact ⟨u, .head ht hu, hn⟩

end LinearOrder

end Game

/-- A congestion game: each player uses a set of facilities, and the payoff from a facility depends
only on the number of its users. `cost f k` is the cost of facility `f` for each user if there are
`k` users. Costs may be negative. -/
structure Congestion (N : Type*) (F : Type*) (R : Type*) where
  /-- the cost of a facility for each of its `k` users -/
  cost : F → ℕ → R

namespace Congestion

variable {F : Type*} [DecidableEq F] [Fintype N] [AddCommGroup R] (C : Congestion N F R)

omit [DecidableEq N] in
/-- The number of players that use the facility `f`. -/
def load (s : N → Finset F) (f : F) : ℕ :=
  ({i | f ∈ s i} : Finset N).card

variable (S) in
/-- The strategic game. The strategies of player `i` are given as a family of sets of facilities.
The payoff is minus the sum of the costs of the chosen facilities. -/
def toGame (use : ∀ i, S i → Finset F) : Game N S R where
  payoff i s := -∑ f ∈ use i (s i), C.cost f (load (fun j => use j (s j)) f)

/-- Rosenthal's potential: for each facility, minus the costs that its users pay if they arrive one
after the other. -/
def potential [Fintype F] (use : ∀ i, S i → Finset F) (s : ∀ i, S i) : R :=
  -∑ f, ∑ k ∈ Finset.range (load (fun j => use j (s j)) f), C.cost f (k + 1)

variable {C}

private theorem load_update (use : ∀ i, S i → Finset F) (s : ∀ i, S i) (i : N) (a : S i) (f : F) :
    load (fun j => use j (update s i a j)) f =
      ({j ∈ Finset.univ.erase i | f ∈ use j (s j)} : Finset N).card +
        if f ∈ use i a then 1 else 0 := by
  have h : ({j | f ∈ use j (update s i a j)} : Finset N) =
      if f ∈ use i a then insert i {j ∈ Finset.univ.erase i | f ∈ use j (s j)}
        else {j ∈ Finset.univ.erase i | f ∈ use j (s j)} := by
    ext j
    by_cases hj : j = i
    · subst hj; split_ifs with h <;> simp [h]
    · split_ifs <;> simp [hj]
  rw [load, h]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- **Rosenthal's theorem**: a congestion game with finitely many facilities has an exact potential.
-/
theorem isExactPotential [Fintype F] (use : ∀ i, S i → Finset F) :
    (C.toGame S use).IsExactPotential (C.potential use) := by
  intro s i a
  -- both sides are differences of a function of the strategy of player `i`
  let n (f : F) : ℕ := ({j ∈ Finset.univ.erase i | f ∈ use j (s j)} : Finset N).card
  have key (b : S i) : (C.toGame S use).payoff i (update s i b) - C.potential use (update s i b) =
      ∑ f, ∑ k ∈ Finset.range (n f), C.cost f (k + 1) := by
    simp only [toGame, potential, update_self, load_update, sub_neg_eq_add]
    rw [← Finset.sum_ite_mem_eq, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · rw [Finset.sum_range_succ, add_sub_cancel_right]
    · simp [n]
  have h1 := key a
  have h2 := key (s i)
  rw [update_eq_self] at h2
  rw [sub_eq_sub_iff_sub_eq_sub, h1, h2]

/-- A congestion game with finitely many players, facilities and strategies has an equilibrium in
pure strategies. -/
theorem exists_isNash [Fintype F] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [LinearOrder R]
    [IsOrderedAddMonoid R] (use : ∀ i, S i → Finset F) : ∃ s, (C.toGame S use).IsNash s :=
  Game.exists_isNash_of_potential
    (isExactPotential use).isOrdinalPotential.isGeneralizedOrdinalPotential

end Congestion

end GameTheory
