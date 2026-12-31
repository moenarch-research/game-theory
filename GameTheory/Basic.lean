/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.WellFounded

/-!
# Strategic games

A game in strategic form has players `N`, strategies `S i` for each player `i`, and a payoff for
each player at each profile of strategies `∀ i, S i`. A profile in which player `i` changes to `a`
is `Function.update s i a`, in the notation of Mathlib. Payoffs only need an order in this file.

* `Game.IsNash`: Nash equilibrium in pure strategies.
* `Game.StrictlyDominates`, `Game.WeaklyDominates`: dominance between strategies of a player.
* `Game.isNash_iff_of_isDominant`: if every player has a dominant strategy then these form the only
  equilibrium.
* `Game.exists_isParetoOptimal`: a finite game has a Pareto optimal profile.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994
* J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54 (1951)
-/

@[expose] public section

namespace GameTheory

open Function

variable {N : Type*} {S : N → Type*} {R : Type*}

variable (N S R) in
/-- A game in strategic form with players `N`, strategies `S i` and payoffs in `R`. -/
structure Game where
  /-- the payoff of a player at a profile of strategies -/
  payoff : N → (∀ i, S i) → R

namespace Game

variable (G : Game N S R)

section Defs

variable [DecidableEq N] [Preorder R]

/-- Against the other strategies in `s`, no strategy of player `i` is better than `a`. The own
strategy `s i` plays no role. -/
def IsBestResponse (i : N) (s : ∀ i, S i) (a : S i) : Prop :=
  ∀ b, G.payoff i (update s i b) ≤ G.payoff i (update s i a)

/-- A Nash equilibrium in pure strategies: no player gains by a change of the own strategy alone. -/
def IsNash (s : ∀ i, S i) : Prop :=
  ∀ i b, G.payoff i (update s i b) ≤ G.payoff i s

/-- A strict equilibrium: every player loses by a change of the own strategy alone. -/
def IsStrictNash (s : ∀ i, S i) : Prop :=
  ∀ i b, b ≠ s i → G.payoff i (update s i b) < G.payoff i s

/-- For player `i`, strategy `a` is better than `b` whatever the others do. -/
def StrictlyDominates (i : N) (a b : S i) : Prop :=
  ∀ s : ∀ i, S i, G.payoff i (update s i b) < G.payoff i (update s i a)

/-- For player `i`, strategy `a` is never worse than `b`, and better in at least one case. -/
def WeaklyDominates (i : N) (a b : S i) : Prop :=
  (∀ s : ∀ i, S i, G.payoff i (update s i b) ≤ G.payoff i (update s i a)) ∧
    ∃ s : ∀ i, S i, G.payoff i (update s i b) < G.payoff i (update s i a)

/-- Strategy `a` of player `i` strictly dominates all others. -/
def IsDominant (i : N) (a : S i) : Prop := ∀ b, b ≠ a → G.StrictlyDominates i a b

end Defs

section Pareto

variable [Preorder R]

/-- In `s` no player is worse off than in `t`, and some player is better off. -/
def ParetoDominates (s t : ∀ i, S i) : Prop :=
  (∀ i, G.payoff i t ≤ G.payoff i s) ∧ ∃ i, G.payoff i t < G.payoff i s

/-- No profile Pareto dominates `s`. -/
def IsParetoOptimal (s : ∀ i, S i) : Prop := ∀ t, ¬ G.ParetoDominates t s

variable {G}

/-- Pareto dominance is transitive. -/
theorem ParetoDominates.trans {s t u : ∀ i, S i} (h : G.ParetoDominates s t)
    (h' : G.ParetoDominates t u) : G.ParetoDominates s u :=
  ⟨fun i => (h'.1 i).trans (h.1 i), let ⟨i, hi⟩ := h.2; ⟨i, (h'.1 i).trans_lt hi⟩⟩

/-- No profile Pareto dominates itself. -/
theorem not_paretoDominates_self (s : ∀ i, S i) : ¬ G.ParetoDominates s s :=
  fun ⟨_, _, h⟩ => lt_irrefl _ h

variable (G) in
/-- A game with finitely many profiles, and at least one, has a Pareto optimal profile. -/
theorem exists_isParetoOptimal [Finite (∀ i, S i)] [Nonempty (∀ i, S i)] :
    ∃ s, G.IsParetoOptimal s := by
  have : IsTrans _ G.ParetoDominates := ⟨fun _ _ _ => .trans⟩
  have : Std.Irrefl G.ParetoDominates := ⟨not_paretoDominates_self⟩
  obtain ⟨s, -, hs⟩ := (Finite.wellFounded_of_trans_of_irrefl G.ParetoDominates).has_min
    Set.univ Set.univ_nonempty
  exact ⟨s, fun t => hs t trivial⟩

end Pareto

section Nash

variable [DecidableEq N] {G}

section Preorder

variable [Preorder R] {s : ∀ i, S i} {i : N} {a b c : S i}

/-- A profile is an equilibrium iff every player gives a best response to the strategies of the
others. -/
theorem isNash_iff_isBestResponse : G.IsNash s ↔ ∀ i, G.IsBestResponse i s (s i) := by
  simp [IsNash, IsBestResponse]

/-- A strict equilibrium is an equilibrium. -/
theorem IsStrictNash.isNash (h : G.IsStrictNash s) : G.IsNash s := fun i b => by
  by_cases hb : b = s i
  · simp [hb]
  · exact (h i b hb).le

/-- Strict dominance is transitive. -/
theorem StrictlyDominates.trans (h : G.StrictlyDominates i a b) (h' : G.StrictlyDominates i b c) :
    G.StrictlyDominates i a c := fun s => (h' s).trans (h s)

/-- Strict dominance implies weak dominance, provided there is a profile at all. -/
theorem StrictlyDominates.weaklyDominates [Nonempty (∀ i, S i)] (h : G.StrictlyDominates i a b) :
    G.WeaklyDominates i a b :=
  ⟨fun s => (h s).le, ‹Nonempty (∀ i, S i)›.elim fun s => ⟨s, h s⟩⟩

/-- A strictly dominated strategy is not part of an equilibrium. -/
theorem IsNash.not_strictlyDominates (h : G.IsNash s) : ¬ G.StrictlyDominates i a (s i) :=
  fun h' => (h i a).not_gt (by simpa using h' s)

/-- If every player has a strategy that strictly dominates all others, then these strategies form
the only equilibrium. -/
theorem isNash_iff_of_isDominant {d : ∀ i, S i} (hd : ∀ i, G.IsDominant i (d i)) :
    G.IsNash s ↔ s = d := by
  constructor
  · intro h
    funext i
    by_contra hne
    exact h.not_strictlyDominates (hd i _ hne)
  · rintro rfl i b
    by_cases hb : b = s i
    · simp [hb]
    · simpa using (hd i b hb s).le

end Preorder

instance [Fintype N] [∀ i, Fintype (S i)] [Preorder R] [DecidableLE R] (s : ∀ i, S i) :
    Decidable (G.IsNash s) :=
  inferInstanceAs (Decidable (∀ i b, G.payoff i (update s i b) ≤ G.payoff i s))

instance [Fintype N] [∀ i, Fintype (S i)] [Preorder R] [DecidableLT R] (i : N) (a b : S i) :
    Decidable (G.StrictlyDominates i a b) :=
  inferInstanceAs (Decidable (∀ s : ∀ i, S i,
    G.payoff i (update s i b) < G.payoff i (update s i a)))

instance [Fintype N] [∀ i, Fintype (S i)] [Preorder R] [DecidableLE R] [DecidableLT R] (i : N)
    (a b : S i) : Decidable (G.WeaklyDominates i a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance [Fintype N] [∀ i, Fintype (S i)] [Preorder R] [DecidableLE R] [DecidableLT R]
    (s : ∀ i, S i) : Decidable (G.IsParetoOptimal s) :=
  inferInstanceAs (Decidable (∀ t, ¬ ((∀ i, G.payoff i s ≤ G.payoff i t) ∧
    ∃ i, G.payoff i s < G.payoff i t)))

end Nash

end Game

end GameTheory
