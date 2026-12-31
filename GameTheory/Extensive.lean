/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Extensive games with perfect information

A finite extensive game with perfect information is a finite tree. At each inner node one player
chooses between finitely many, at least one, continuations. At each leaf every player gets a payoff.
A profile of strategies fixes a choice at every node, also at nodes that it does not reach.

* `GameTree.oneShotDeviation_iff`: a profile is a subgame perfect equilibrium iff no player gains by
  a change at a single node.
* `GameTree.isSubgamePerfect_backwardInduction`: **Kuhn's theorem**, backward induction gives a
  subgame perfect equilibrium. So every such game has one, in pure strategies.
* `GameTree.IsSubgamePerfect.eq_backwardInduction`: it is the only one if no player is indifferent
  between outcomes of different moves.
* `GameTree.isNash_strategicForm_iff`: Nash equilibria of the tree are those of its strategic form.
* `GameTree.guarantees_or`: **Zermelo's theorem**, for two players and any set of outcomes, either
  one player can force an outcome in the set or the other can force one outside of it.

There are no chance moves and no infinite plays.

The names follow present usage. Zermelo wrote about chess, with finitely many positions but possibly
infinite plays. His main question was in how many moves a win can be forced, and he did not use
backward induction; see Schwalbe and Walker. The theorem here is the later version for finite trees.

## References

* E. Zermelo, *Über eine Anwendung der Mengenlehre auf die Theorie des Schachspiels*, Proceedings of
  the Fifth International Congress of Mathematicians (1913)
* U. Schwalbe and P. Walker, *Zermelo and the early history of game theory*, Games and Economic
  Behavior 34 (2001)
* H. W. Kuhn, *Extensive games and the problem of information*, in: Contributions to the Theory of
  Games II, Annals of Mathematics Studies 28 (1953)
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, chapter 6
-/

@[expose] public section

namespace GameTheory

universe u v

/-- A finite game tree with perfect information, players `N` and payoffs in `R`. -/
inductive GameTree (N : Type u) (R : Type v) : Type (max u v)
  /-- the game is over, with the given payoffs -/
  | leaf (payoff : N → R) : GameTree N R
  /-- `player` chooses one of `k + 1` continuations -/
  | node (player : N) {k : ℕ} (next : Fin (k + 1) → GameTree N R) : GameTree N R

namespace GameTree

variable {N : Type u} {R : Type v}

instance [Inhabited R] : Inhabited (GameTree N R) := ⟨leaf fun _ => default⟩

/-- A profile of strategies: a choice at every node. The choices at the nodes of player `i` form the
strategy of player `i`. -/
def Profile : GameTree N R → Type
  | leaf _ => PUnit
  | node _ (k := k) next => Fin (k + 1) × ∀ j, Profile (next j)

instance Profile.instFintype : (t : GameTree N R) → Fintype t.Profile
  | leaf _ => inferInstanceAs (Fintype PUnit)
  | node _ next =>
    have := fun j => instFintype (next j)
    inferInstanceAs (Fintype (Fin _ × ∀ j, (next j).Profile))

/-- The payoffs that are reached if everyone follows the profile. -/
def outcome : (t : GameTree N R) → t.Profile → N → R
  | leaf u, _ => u
  | node _ next, σ => (next σ.1).outcome (σ.2 σ.1)

/-- The two profiles make the same choices at all nodes that do not belong to player `i`. -/
def DiffersOnlyAt (i : N) : (t : GameTree N R) → t.Profile → t.Profile → Prop
  | leaf _, _, _ => True
  | node p next, σ, τ => (p ≠ i → σ.1 = τ.1) ∧ ∀ j, (next j).DiffersOnlyAt i (σ.2 j) (τ.2 j)

/-- The two profiles make the same choices at all nodes of player `i`. -/
def AgreesAt (i : N) : (t : GameTree N R) → t.Profile → t.Profile → Prop
  | leaf _, _, _ => True
  | node p next, σ, τ => (p = i → σ.1 = τ.1) ∧ ∀ j, (next j).AgreesAt i (σ.2 j) (τ.2 j)

/-- A Nash equilibrium: no player gains by any change of the own choices alone. -/
def IsNash [LE R] (t : GameTree N R) (σ : t.Profile) : Prop :=
  ∀ i τ, t.DiffersOnlyAt i σ τ → t.outcome τ i ≤ t.outcome σ i

/-- A subgame perfect equilibrium: in the game and in each subgame, what the profile says about that
subgame is a Nash equilibrium. -/
def IsSubgamePerfect [LE R] : (t : GameTree N R) → t.Profile → Prop
  | leaf u, σ => (leaf u).IsNash σ
  | node p next, σ => (node p next).IsNash σ ∧ ∀ j, (next j).IsSubgamePerfect (σ.2 j)

/-- At no node, reached or not, does the player to move gain by a change of the choice at this node
alone. -/
def NoOneShotDeviation [LE R] : (t : GameTree N R) → t.Profile → Prop
  | leaf _, _ => True
  | node p next, σ =>
    (∀ j, (next j).outcome (σ.2 j) p ≤ (next σ.1).outcome (σ.2 σ.1) p) ∧
      ∀ j, (next j).NoOneShotDeviation (σ.2 j)

/-- A profile does not differ from itself. -/
theorem DiffersOnlyAt.refl (i : N) : ∀ (t : GameTree N R) (σ : t.Profile), t.DiffersOnlyAt i σ σ
  | leaf _, _ => trivial
  | node _ next, σ => ⟨fun _ => rfl, fun j => refl i (next j) (σ.2 j)⟩

/-- A profile agrees with itself. -/
theorem AgreesAt.refl (i : N) : ∀ (t : GameTree N R) (σ : t.Profile), t.AgreesAt i σ σ
  | leaf _, _ => trivial
  | node _ next, σ => ⟨fun _ => rfl, fun j => refl i (next j) (σ.2 j)⟩

/-- The profile that always takes the first continuation. -/
def Profile.first : (t : GameTree N R) → t.Profile
  | leaf _ => ⟨⟩
  | node _ next => (0, fun j => first (next j))

instance (t : GameTree N R) : Inhabited t.Profile := ⟨.first t⟩

instance DiffersOnlyAt.instDecidable [DecidableEq N] (i : N) :
    (t : GameTree N R) → (σ τ : t.Profile) → Decidable (t.DiffersOnlyAt i σ τ)
  | leaf _, _, _ => .isTrue trivial
  | node p next, σ, τ =>
    have := fun j => instDecidable i (next j) (σ.2 j) (τ.2 j)
    inferInstanceAs (Decidable ((p ≠ i → (σ.1 : Fin _) = τ.1) ∧
      ∀ j, (next j).DiffersOnlyAt i (σ.2 j) (τ.2 j)))

instance [Fintype N] [DecidableEq N] [LE R] [DecidableLE R] (t : GameTree N R) (σ : t.Profile) :
    Decidable (t.IsNash σ) :=
  inferInstanceAs (Decidable (∀ i τ, t.DiffersOnlyAt i σ τ → t.outcome τ i ≤ t.outcome σ i))

instance IsSubgamePerfect.instDecidable [Fintype N] [DecidableEq N] [LE R] [DecidableLE R] :
    (t : GameTree N R) → (σ : t.Profile) → Decidable (t.IsSubgamePerfect σ)
  | leaf u, σ => inferInstanceAs (Decidable ((leaf u).IsNash σ))
  | node p next, σ =>
    have := fun j => instDecidable (next j) (σ.2 j)
    inferInstanceAs (Decidable ((node p next).IsNash σ ∧ ∀ j, (next j).IsSubgamePerfect (σ.2 j)))

section Preorder

variable [Preorder R]

/-- If no player gains by a change at a single node, then no player gains by any change of the own
choices. -/
theorem NoOneShotDeviation.isNash : ∀ {t : GameTree N R} {σ : t.Profile},
    t.NoOneShotDeviation σ → t.IsNash σ
  | leaf _, _, _, _, _, _ => le_rfl
  | node p next, σ, h, i, τ, hτ => by
    refine ((h.2 τ.1).isNash i (τ.2 τ.1) (hτ.2 τ.1)).trans ?_
    by_cases hp : p = i
    · subst hp; exact h.1 τ.1
    · change _ ≤ (next σ.1).outcome (σ.2 σ.1) i
      rw [hτ.1 hp]

/-- **The one-shot deviation principle**: a profile is a subgame perfect equilibrium iff no player
gains by a change at a single node. -/
theorem oneShotDeviation_iff : ∀ {t : GameTree N R} {σ : t.Profile},
    t.IsSubgamePerfect σ ↔ t.NoOneShotDeviation σ
  | leaf _, _ => ⟨fun _ => trivial, fun h => h.isNash⟩
  | node p next, σ => by
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => oneShotDeviation_iff.mp (h.2 j)⟩
      exact h.1 p (j, σ.2) ⟨fun hp => (hp rfl).elim, fun j => .refl p _ _⟩
    · exact fun h => ⟨h.isNash, fun j => oneShotDeviation_iff.mpr (h.2 j)⟩

/-- A subgame perfect equilibrium is a Nash equilibrium. -/
theorem IsSubgamePerfect.isNash {t : GameTree N R} {σ : t.Profile} (h : t.IsSubgamePerfect σ) :
    t.IsNash σ := (oneShotDeviation_iff.mp h).isNash

end Preorder

section BackwardInduction

variable [LinearOrder R]

/-- The first place where `f` is maximal. -/
def argmax : {k : ℕ} → (Fin (k + 1) → R) → Fin (k + 1)
  | 0, _ => 0
  | k + 1, f =>
    let j := (argmax fun i : Fin (k + 1) => f i.succ).succ
    if f j ≤ f 0 then 0 else j

/-- The value of `f` at `argmax f` is the greatest one. -/
theorem le_argmax : ∀ {k : ℕ} (f : Fin (k + 1) → R) (i : Fin (k + 1)), f i ≤ f (argmax f)
  | 0, f, i => by rw [Fin.fin_one_eq_zero i]; rfl
  | k + 1, f, i => by
    have h (i : Fin (k + 1)) := le_argmax (fun i : Fin (k + 1) => f i.succ) i
    unfold argmax
    dsimp only
    split_ifs with h0
    · exact i.cases le_rfl fun i => (h i).trans h0
    · exact i.cases (le_of_not_ge h0) h

/-- Backward induction: solve the subgames first, and then choose the best of them. -/
def backwardInduction : (t : GameTree N R) → t.Profile
  | leaf _ => ⟨⟩
  | node p next =>
    (argmax fun j => (next j).outcome (next j).backwardInduction p,
      fun j => (next j).backwardInduction)

/-- No player gains by a change at a single node of the profile found by backward induction. -/
theorem noOneShotDeviation_backwardInduction :
    ∀ t : GameTree N R, t.NoOneShotDeviation t.backwardInduction
  | leaf _ => trivial
  | node p next =>
    ⟨le_argmax fun j => (next j).outcome (next j).backwardInduction p,
      fun j => noOneShotDeviation_backwardInduction (next j)⟩

/-- **Kuhn's theorem**: backward induction gives a subgame perfect equilibrium. -/
theorem isSubgamePerfect_backwardInduction (t : GameTree N R) :
    t.IsSubgamePerfect t.backwardInduction :=
  oneShotDeviation_iff.mpr (noOneShotDeviation_backwardInduction t)

/-- The payoffs at the leaves of a tree. -/
def leaves : GameTree N R → Set (N → R)
  | leaf u => {u}
  | node _ next => ⋃ j, (next j).leaves

omit [LinearOrder R] in
/-- Every profile leads to a leaf. -/
theorem outcome_mem_leaves : ∀ (t : GameTree N R) (σ : t.Profile), t.outcome σ ∈ t.leaves
  | leaf _, _ => rfl
  | node _ next, σ => Set.mem_iUnion.mpr ⟨σ.1, outcome_mem_leaves (next σ.1) (σ.2 σ.1)⟩

/-- At no node is the player to move indifferent between a leaf that can be reached after one move
and a leaf that can be reached after another. -/
def NoTies : GameTree N R → Prop
  | leaf _ => True
  | node p next => (∀ i j, i ≠ j → ∀ u ∈ (next i).leaves, ∀ v ∈ (next j).leaves, u p ≠ v p) ∧
      ∀ j, (next j).NoTies

/-- Without ties, backward induction gives the only subgame perfect equilibrium. -/
theorem IsSubgamePerfect.eq_backwardInduction : ∀ {t : GameTree N R} {σ : t.Profile},
    t.NoTies → t.IsSubgamePerfect σ → σ = t.backwardInduction
  | leaf _, _, _, _ => rfl
  | node p next, σ, ht, h => by
    have h2 : σ.2 = fun j => (next j).backwardInduction :=
      funext fun j => (h.2 j).eq_backwardInduction (ht.2 j)
    have h' := (oneShotDeviation_iff.mp h).1
    refine Prod.ext ?_ h2
    by_contra hne
    rw [h2] at h'
    refine ht.1 _ _ hne _ (outcome_mem_leaves _ _) _ (outcome_mem_leaves _ _)
      (le_antisymm ?_ (h' (argmax fun j => (next j).outcome (next j).backwardInduction p)))
    exact le_argmax (fun j => (next j).outcome (next j).backwardInduction p) σ.1

end BackwardInduction

section StrategicForm

/-- The profile in which at each node the player to move follows the own one of the given plans. -/
def merge : (t : GameTree N R) → (N → t.Profile) → t.Profile
  | leaf _, _ => ⟨⟩
  | node p next, σ => ((σ p).1, fun j => (next j).merge fun i => (σ i).2 j)

/-- The strategic form. A strategy of a player is a plan for all nodes, of which only the part for
the own nodes matters. -/
def strategicForm (t : GameTree N R) : Game N (fun _ => t.Profile) R where
  payoff i σ := t.outcome (t.merge σ) i

/-- The merged profile follows the plan of player `i` at the nodes of player `i`. -/
theorem agreesAt_merge (i : N) : ∀ (t : GameTree N R) (σ : N → t.Profile),
    t.AgreesAt i (σ i) (t.merge σ)
  | leaf _, _ => trivial
  | node _ next, σ => ⟨fun hp => by rw [merge, hp],
      fun j => agreesAt_merge i (next j) fun q => (σ q).2 j⟩

variable [DecidableEq N]

private theorem differsOnlyAt_merge_update (i : N) : ∀ (t : GameTree N R) (σ : N → t.Profile)
    (τ : t.Profile), t.DiffersOnlyAt i (t.merge σ) (t.merge (Function.update σ i τ))
  | leaf _, _, _ => trivial
  | node p next, σ, τ => by
    refine ⟨fun hp => by simp [merge, Function.update_of_ne hp], fun j => ?_⟩
    have h : (fun q => (Function.update σ i τ q).2 j) =
        Function.update (fun q => (σ q).2 j) i (τ.2 j) := by
      funext q
      by_cases hq : q = i
      · subst hq; simp
      · simp [hq]
    have := differsOnlyAt_merge_update i (next j) (fun q => (σ q).2 j) (τ.2 j)
    rw [← h] at this
    exact this

private theorem merge_update_eq (i : N) : ∀ (t : GameTree N R) (σ : N → t.Profile) (τ : t.Profile),
    t.DiffersOnlyAt i (t.merge σ) τ → t.merge (Function.update σ i τ) = τ
  | leaf _, _, _, _ => rfl
  | node p next, σ, τ, h => by
    refine Prod.ext ?_ (funext fun j => ?_)
    · by_cases hp : p = i
      · subst hp; simp [merge]
      · simpa [merge, hp] using h.1 hp
    · have h' : (fun q => (Function.update σ i τ q).2 j) =
          Function.update (fun q => (σ q).2 j) i (τ.2 j) := by
        funext q
        by_cases hq : q = i
        · subst hq; simp
        · simp [hq]
      change (next j).merge (fun q => (Function.update σ i τ q).2 j) = τ.2 j
      rw [h']
      exact merge_update_eq i (next j) _ _ (h.2 j)

/-- The equilibria of the strategic form are the profiles of plans that form an equilibrium of the
tree. -/
theorem isNash_strategicForm_iff [Preorder R] {t : GameTree N R} {σ : N → t.Profile} :
    t.strategicForm.IsNash σ ↔ t.IsNash (t.merge σ) := by
  constructor
  · intro h i τ hτ
    have := h i τ
    simpa only [strategicForm, merge_update_eq i t σ τ hτ] using this
  · exact fun h i τ => h i _ (differsOnlyAt_merge_update i t σ τ)

end StrategicForm

section Zermelo

/-- Player `i` has a strategy that forces an outcome in `P`, whatever the others do. -/
def Guarantees (i : N) (t : GameTree N R) (P : Set (N → R)) : Prop :=
  ∃ σ : t.Profile, ∀ τ, t.AgreesAt i σ τ → t.outcome τ ∈ P

variable {t : GameTree (Fin 2) R} {P : Set (Fin 2 → R)}

/-- What one player can force at the root: some continuation at the own nodes, all of them at the
nodes of others. -/
theorem guarantees_node_iff {i p : N} {k : ℕ} {next : Fin (k + 1) → GameTree N R}
    {P : Set (N → R)} : (node p next).Guarantees i P ↔
      (p = i ∧ ∃ j, (next j).Guarantees i P) ∨ (p ≠ i ∧ ∀ j, (next j).Guarantees i P) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    have key (j : Fin (k + 1)) (hj : p = i → σ.1 = j) : (next j).Guarantees i P :=
      ⟨σ.2 j, fun τ hτ => by
        have h := hσ (j, Function.update σ.2 j τ) ⟨hj, fun j' => ?_⟩
        · change (next j).outcome (Function.update σ.2 j τ j) ∈ P at h
          rwa [Function.update_self] at h
        · by_cases h : j' = j
          · subst h; simpa using hτ
          · simpa [h] using AgreesAt.refl i (next j') (σ.2 j')⟩
    by_cases hp : p = i
    · exact .inl ⟨hp, σ.1, key σ.1 fun _ => rfl⟩
    · exact .inr ⟨hp, fun j => key j fun h => (hp h).elim⟩
  · rintro (⟨hp, j, σ, hσ⟩ | ⟨hp, h⟩)
    · refine ⟨(j, Function.update (fun j => Profile.first (next j)) j σ), fun τ hτ => ?_⟩
      have h1 : j = τ.1 := hτ.1 hp
      have h2 := hτ.2 j
      simp only [Function.update_self] at h2
      change (next τ.1).outcome (τ.2 τ.1) ∈ P
      rw [← h1]
      exact hσ _ h2
    · choose σ hσ using h
      exact ⟨(0, σ), fun τ hτ => hσ τ.1 (τ.2 τ.1) (hτ.2 τ.1)⟩

/-- **Zermelo's theorem**: in a finite game of two players with perfect information, for any set of
outcomes, player `0` can force an outcome in the set or player `1` can force one outside of it. This
is the modern version for finite trees, not the statement of Zermelo's paper; see the start of this
file. -/
theorem guarantees_or : ∀ (t : GameTree (Fin 2) R) (P : Set (Fin 2 → R)),
    t.Guarantees 0 P ∨ t.Guarantees 1 Pᶜ
  | leaf u, P => by
    by_cases h : u ∈ P
    · exact .inl ⟨⟨⟩, fun _ _ => h⟩
    · exact .inr ⟨⟨⟩, fun _ _ => h⟩
  | node p next, P => by
    simp only [guarantees_node_iff]
    have ih (j) := guarantees_or (next j) P
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · by_cases h : ∃ j, (next j).Guarantees 0 P
      · exact .inl (.inl ⟨rfl, h⟩)
      · exact .inr (.inr ⟨by decide, fun j => (ih j).resolve_left fun hj => h ⟨j, hj⟩⟩)
    · by_cases h : ∀ j, (next j).Guarantees 0 P
      · exact .inl (.inr ⟨by decide, h⟩)
      · obtain ⟨j, hj⟩ := not_forall.mp h
        exact .inr (.inl ⟨rfl, j, (ih j).resolve_left hj⟩)

/-- The two cases of Zermelo's theorem exclude each other. -/
theorem guarantees_zero_iff : t.Guarantees 0 P ↔ ¬ t.Guarantees 1 Pᶜ := by
  refine ⟨?_, fun h => (guarantees_or t P).resolve_right h⟩
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
  exact hτ (t.merge ![σ, τ]) (agreesAt_merge 1 t ![σ, τ])
    (hσ (t.merge ![σ, τ]) (agreesAt_merge 0 t ![σ, τ]))

/-- **Win, draw or loss**: let `W i` be the outcomes that count as a win of player `i`. Then one of
the two players can force a win, or each of them can prevent that the other one wins. -/
theorem win_or_draw (t : GameTree (Fin 2) R) (W : Fin 2 → Set (Fin 2 → R)) :
    t.Guarantees 0 (W 0) ∨ t.Guarantees 1 (W 1) ∨
      (t.Guarantees 0 (W 1)ᶜ ∧ t.Guarantees 1 (W 0)ᶜ) := by
  rcases guarantees_or t (W 0) with h | h
  · exact .inl h
  · rcases guarantees_or t (W 1)ᶜ with h' | h'
    · exact .inr (.inr ⟨h', h⟩)
    · exact .inr (.inl (by simpa using h'))

end Zermelo

end GameTree

end GameTheory
