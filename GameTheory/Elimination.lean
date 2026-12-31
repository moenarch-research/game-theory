/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Relation

/-!
# Iterated elimination of strictly dominated strategies

A stage of the elimination is a set `T i` of remaining strategies for each player. In one step any
number of strategies may be removed, of one or of several players, if each of them is strictly
dominated: by a remaining strategy, against all profiles of remaining strategies.

* `Game.isNash_iff_of_elimination`: in a finite game the elimination neither removes nor adds
  equilibria.
* `Game.elimination_unique`: in a finite game the order of elimination does not matter. All maximal
  eliminations end with the same strategies.
* `Game.isNash_iff_of_solvable`: if one profile remains, it is the only equilibrium.

Finitely many strategies per player are needed: without that, all strategies may be dominated.
Dominance is by pure strategies here. Osborne and Rubinstein, section 4.2, also allow dominance by a
mixed strategy, which can remove more. For this kind of dominance see `Game.StrictlyDominatesMixed`;
its iteration is not treated.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994
* I. Gilboa, E. Kalai and E. Zemel, *On the order of eliminating dominated strategies*, Operations
  Research Letters 9 (1990)
-/

@[expose] public section

namespace GameTheory

open Function Relation

variable {N : Type*} [DecidableEq N] {S : N → Type*} {R : Type*}

namespace Game

section Defs

variable [Preorder R] (G : Game N S R)

/-- Among the strategies in `T`, the strategy `a` of player `i` is better than `b` against all
profiles. -/
def DominatesIn (T : ∀ i, Set (S i)) (i : N) (a b : S i) : Prop :=
  ∀ s : ∀ i, S i, (∀ j, s j ∈ T j) → G.payoff i (update s i b) < G.payoff i (update s i a)

/-- One step of the elimination, from `T` to `T'`: strategies are only removed, and each removed one
is strictly dominated by a pure strategy in `T`. -/
def EliminationStep (T T' : ∀ i, Set (S i)) : Prop :=
  (∀ i, T' i ⊆ T i) ∧ ∀ i, ∀ b ∈ T i, b ∉ T' i → ∃ a ∈ T i, G.DominatesIn T i a b

/-- `T` is what remains after finitely many steps of elimination from the full game. -/
def Elimination (T : ∀ i, Set (S i)) : Prop :=
  ReflTransGen G.EliminationStep (fun _ => Set.univ) T

/-- No strategy in `T` is strictly dominated by another one in `T`: the elimination cannot go on. -/
def IsReduced (T : ∀ i, Set (S i)) : Prop :=
  ∀ i, ∀ b ∈ T i, ¬ ∃ a ∈ T i, G.DominatesIn T i a b

/-- A Nash equilibrium of the game in which each player `i` may only use strategies in `T i`. -/
def IsNashIn (T : ∀ i, Set (S i)) (s : ∀ i, S i) : Prop :=
  (∀ i, s i ∈ T i) ∧ ∀ i, ∀ b ∈ T i, G.payoff i (update s i b) ≤ G.payoff i s

variable {G}

/-- If all strategies are left, the equilibria among them are those of the game. -/
theorem isNashIn_univ {s : ∀ i, S i} : G.IsNashIn (fun _ => Set.univ) s ↔ G.IsNash s := by
  simp [IsNashIn, IsNash]

/-- If all strategies are left, dominance among them is strict dominance in the game. -/
theorem dominatesIn_univ {i : N} {a b : S i} :
    G.DominatesIn (fun _ => Set.univ) i a b ↔ G.StrictlyDominates i a b := by
  simp [DominatesIn, StrictlyDominates]

/-- Dominance stays when strategies are removed. -/
theorem DominatesIn.mono {T T' : ∀ i, Set (S i)} {i : N} {a b : S i} (h : G.DominatesIn T i a b)
    (hT : ∀ i, T' i ⊆ T i) : G.DominatesIn T' i a b :=
  fun s hs => h s fun j => hT j (hs j)

end Defs

variable [LinearOrder R] {G : Game N S R} [∀ i, Finite (S i)] {T T' T₁ T₂ : ∀ i, Set (S i)}

/-- One step of elimination keeps exactly the equilibria. -/
theorem EliminationStep.isNashIn_iff (h : G.EliminationStep T T') {s : ∀ i, S i} :
    G.IsNashIn T s ↔ G.IsNashIn T' s := by
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨fun i => by_contra fun hi => ?_, fun i b hb => hn i b (h.1 i hb)⟩
    obtain ⟨a, ha, hd⟩ := h.2 i _ (hs i) hi
    exact (hn i a ha).not_gt (by simpa using hd s hs)
  · rintro ⟨hs, hn⟩
    have hs' : ∀ j, s j ∈ T j := fun j => h.1 j (hs j)
    refine ⟨hs', fun i b hb => ?_⟩
    -- a best response in `T i` is not dominated, so it is still in `T' i`
    obtain ⟨a, ha, hmax⟩ := (T i).toFinite.exists_maximalFor
      (fun a => G.payoff i (update s i a)) _ ⟨b, hb⟩
    have ha' : a ∈ T' i := by
      by_contra hn'
      obtain ⟨c, hc, hd⟩ := h.2 i a ha hn'
      exact (hd s hs').not_ge (hmax hc (hd s hs').le)
    exact (le_total _ _).elim (fun h' => (hmax hb h').trans (hn i a ha'))
      fun h' => h'.trans (hn i a ha')

/-- **Iterated elimination of strictly dominated strategies** keeps exactly the Nash equilibria, if
each player has finitely many strategies. Dominance is by pure strategies. -/
theorem isNash_iff_of_elimination (h : G.Elimination T) {s : ∀ i, S i} :
    G.IsNash s ↔ G.IsNashIn T s := by
  rw [← isNashIn_univ]
  induction h with
  | refl => rfl
  | tail _ h ih => rw [ih, h.isNashIn_iff]

/-- If the elimination leaves a single profile then this is the only equilibrium. -/
theorem isNash_iff_of_solvable {d : ∀ i, S i} (h : G.Elimination fun i => {d i})
    {s : ∀ i, S i} : G.IsNash s ↔ s = d := by
  rw [isNash_iff_of_elimination h]
  constructor
  · exact fun hs => funext hs.1
  · rintro rfl
    exact ⟨fun _ => rfl, fun i b hb => by rw [Set.mem_singleton_iff.mp hb, update_eq_self]⟩

/-- A strategy that is removed is dominated by one that is not. -/
private theorem EliminationStep.exists_dominatesIn (h : G.EliminationStep T T') {s : ∀ i, S i}
    (hs : ∀ i, s i ∈ T i) {i : N} {b : S i} (hb : b ∈ T i) (hb' : b ∉ T' i) :
    ∃ a ∈ T' i, G.DominatesIn T i a b := by
  obtain ⟨a₀, ha₀, hd₀⟩ := h.2 i b hb hb'
  obtain ⟨a, ⟨ha, hd⟩, hmax⟩ := ({a | a ∈ T i ∧ G.DominatesIn T i a b} : Set (S i)).toFinite
    |>.exists_maximalFor (fun a => G.payoff i (update s i a)) _ ⟨a₀, ha₀, hd₀⟩
  refine ⟨a, by_contra fun hn => ?_, hd⟩
  obtain ⟨c, hc, hca⟩ := h.2 i a ha hn
  exact (hca s hs).not_ge (hmax ⟨hc, fun s' hs' => (hd s' hs').trans (hca s' hs')⟩ (hca s hs).le)

/-- Every strategy is matched by a remaining one, against all profiles of remaining strategies. In
particular a strategy of each player remains. -/
private theorem Elimination.exists_ge [Nonempty (∀ i, S i)] (h : G.Elimination T) :
    ∀ i b, ∃ a ∈ T i, ∀ s : ∀ i, S i, (∀ j, s j ∈ T j) →
      G.payoff i (update s i b) ≤ G.payoff i (update s i a) := by
  induction h with
  | refl => exact fun i b => ⟨b, trivial, fun _ _ => le_rfl⟩
  | @tail U U' _ h ih =>
    intro i b
    obtain ⟨a, ha, hab⟩ := ih i b
    by_cases ha' : a ∈ U' i
    · exact ⟨a, ha', fun s hs => hab s fun j => h.1 j (hs j)⟩
    · choose s hs using fun j => ih j (Classical.arbitrary (∀ i, S i) j)
      obtain ⟨c, hc, hca⟩ := h.exists_dominatesIn (fun j => (hs j).1) ha ha'
      exact ⟨c, hc, fun s hs => (hab s fun j => h.1 j (hs j)).trans
        (hca s fun j => h.1 j (hs j)).le⟩

private theorem Elimination.subset_of_isReduced [Nonempty (∀ i, S i)] (h₁ : G.Elimination T₁)
    (hr : G.IsReduced T₁) (h₂ : G.Elimination T₂) (i : N) : T₁ i ⊆ T₂ i := by
  induction h₂ generalizing i with
  | refl => exact Set.subset_univ _
  | tail _ h ih =>
    intro b hb
    by_contra hb'
    obtain ⟨a, -, hab⟩ := h.2 i b (ih i hb) hb'
    obtain ⟨c, hc, hca⟩ := h₁.exists_ge i a
    exact hr i b hb ⟨c, hc, fun s hs => (hab.mono ih s hs).trans_le (hca s hs)⟩

/-- **The order of elimination does not matter**: if each player has finitely many strategies, all
eliminations of strategies that are strictly dominated by pure strategies end with the same
strategies, if they cannot be continued. -/
theorem elimination_unique (h₁ : G.Elimination T₁) (hr₁ : G.IsReduced T₁)
    (h₂ : G.Elimination T₂) (hr₂ : G.IsReduced T₂) : T₁ = T₂ := by
  cases isEmpty_or_nonempty (∀ i, S i) with
  | inl h =>
    -- without any profile everything is dominated, so nothing remains
    have key {T : ∀ i, Set (S i)} (hr : G.IsReduced T) (i : N) : T i = ∅ :=
      Set.eq_empty_of_forall_notMem fun b hb => hr i b hb ⟨b, hb, fun s => h.elim s⟩
    exact funext fun i => (key hr₁ i).trans (key hr₂ i).symm
  | inr h =>
    exact funext fun i =>
      (h₁.subset_of_isReduced hr₁ h₂ i).antisymm (h₂.subset_of_isReduced hr₂ h₁ i)

variable (G) in
/-- In a finite game there is an elimination that cannot be continued. -/
theorem exists_elimination_isReduced [Finite N] : ∃ T, G.Elimination T ∧ G.IsReduced T := by
  obtain ⟨T, hT, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (α := ∀ i, Set (S i)) (· < ·)).has_min {T | G.Elimination T} ⟨_, .refl⟩
  refine ⟨T, hT, fun i b hb hd => ?_⟩
  let T' : ∀ i, Set (S i) := fun i => {b ∈ T i | ¬ ∃ a ∈ T i, G.DominatesIn T i a b}
  have hstep : G.EliminationStep T T' :=
    ⟨fun i b hb => hb.1, fun i b hb hb' => by_contra fun h => hb' ⟨hb, h⟩⟩
  refine hmin T' (hT.tail hstep) (lt_of_le_of_ne (fun i => hstep.1 i) fun h => ?_)
  have hb' : b ∈ T' i := h ▸ hb
  exact hb'.2 hd

end Game

end GameTheory
