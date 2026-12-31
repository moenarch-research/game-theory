/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import GameTheory

/-! Exhaustive checks on small games. The numbers were also found by a separate program that does
not use the definitions of the library. The large counts are run with `#guard`, which evaluates
compiled code. The others are checked by the kernel. -/

namespace GameTheoryTest

open GameTheory

/-- The two-player game with two strategies each whose eight payoffs are the entries of `u`. -/
def small (u : Fin 8 → Bool) : Game (Fin 2) (fun _ => Bool) ℕ where
  payoff i s := (u (Fin.ofNat 8 ((s 0).toNat * 4 + (s 1).toNat * 2 + i))).toNat

/-- Of the 256 games with payoffs 0 and 1, exactly two have no equilibrium in pure strategies: the
two forms of matching pennies. -/
example : ({u | ∀ s, ¬ (small u).IsNash s} : Finset (Fin 8 → Bool)).card = 2 := by
  decide +kernel

-- Together they have 576 equilibria.
#guard ({q | (small q.1).IsNash q.2} : Finset ((Fin 8 → Bool) × (Fin 2 → Bool))).card = 576

/-- No strictly dominated strategy is part of an equilibrium. A weakly dominated one can be. -/
example : (∀ u s, (small u).IsNash s → ∀ i a, ¬ (small u).StrictlyDominates i a (s i)) ∧
    ∃ u s, (small u).IsNash s ∧ ∃ i a, (small u).WeaklyDominates i a (s i) := by
  constructor
  · exact fun u s h i a => h.not_strictlyDominates
  · exact ⟨![false, false, false, false, false, false, true, true], ![false, false], by
      decide +kernel⟩

/-- Player 0 moves, then player 1, with two moves each. -/
def tree (u : Fin 8 → Bool) : GameTree (Fin 2) ℕ :=
  let l (n : Fin 4) : GameTree (Fin 2) ℕ :=
    .leaf fun i => (u (Fin.ofNat 8 (n * 2 + i))).toNat
  .node 0 (k := 1) ![.node 1 (k := 1) ![l 0, l 1], .node 1 (k := 1) ![l 2, l 3]]

/-- A profile for `tree u`: the move of player 0 and the answers of player 1. -/
def plan (u : Fin 8 → Bool) (q : Fin 2 × Fin 2 × Fin 2) : (tree u).Profile :=
  (q.1, Fin.cases (q.2.1, fun j => j.cases ⟨⟩ fun j => j.cases ⟨⟩ fun j => j.elim0)
    fun j => j.cases (q.2.2, fun j => j.cases ⟨⟩ fun j => j.cases ⟨⟩ fun j => j.elim0)
      fun j => j.elim0)

-- The 256 trees have 1152 Nash equilibria, and 864 of them are subgame perfect.
#guard ({q | (tree q.1).IsNash (plan q.1 q.2)} :
  Finset ((Fin 8 → Bool) × (Fin 2 × Fin 2 × Fin 2))).card = 1152

#guard ({q | (tree q.1).IsSubgamePerfect (plan q.1 q.2)} :
  Finset ((Fin 8 → Bool) × (Fin 2 × Fin 2 × Fin 2))).card = 864

/-- One can decide whether a change at a single node pays. -/
instance decidableNoOneShotDeviation :
    (t : GameTree (Fin 2) ℕ) → (σ : t.Profile) → Decidable (t.NoOneShotDeviation σ)
  | .leaf _, _ => .isTrue trivial
  | .node p next, σ =>
    have := fun j => decidableNoOneShotDeviation (next j) (σ.2 j)
    inferInstanceAs (Decidable
      ((∀ j, (next j).outcome (σ.2 j) p ≤ (next σ.1).outcome (σ.2 σ.1) p) ∧
        ∀ j, (next j).NoOneShotDeviation (σ.2 j)))

/-- All payoffs, by the bits of a number. -/
def bits (k : ℕ) (n : Fin 8) : Bool := k.testBit n

/-- All profiles of `tree u`. -/
def plans : List (Fin 2 × Fin 2 × Fin 2) :=
  [0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].map fun c => (a, b, c)

/- The one-shot deviation principle for all 256 trees and all profiles. -/
#guard (List.range 256).all fun k => plans.all fun q =>
  decide ((tree (bits k)).NoOneShotDeviation (plan _ q)) =
    decide ((tree (bits k)).IsSubgamePerfect (plan _ q))

/-- The strategic form by hand: player 0 chooses `a`, and player 1 chooses answers to both moves. -/
def table (u : Fin 8 → Bool) :
    Game (Fin 2) (fun i => if i = 0 then Fin 2 else Fin 2 × Fin 2) ℕ where
  payoff i s :=
    let a : Fin 2 := s 0
    let b : Fin 2 × Fin 2 := s 1
    (u (Fin.ofNat 8 (a * 4 + (if a = 0 then b.1 else b.2) * 2 + i))).toNat

/- The payoffs in the strategic form are those of this table, for all trees and all pairs of plans.
What a plan says about the nodes of the other player does not matter. -/
#guard (List.range 256).all fun k => plans.all fun q => plans.all fun q' =>
  let u := bits k
  List.ofFn ((tree u).strategicForm.payoff · ![plan u q, plan u q']) =
    List.ofFn ((table u).payoff · (Fin.cons q.1 (Fin.cons q'.2 finZeroElim)))

/-- Two players and two facilities with costs from 0 to 2: four numbers, by the digits of `k` in
base three. A player uses one facility, or both. -/
def costs (k : ℕ) : Congestion (Fin 2) (Fin 2) ℤ :=
  ⟨fun f n => (k / 3 ^ (f.val * 2 + (n - 1)) % 3 : ℕ)⟩

/-- The facilities of the three strategies. -/
def facilities : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]

/- In all 81 congestion games of this kind the profiles with the greatest potential are equilibria.
-/
#guard (List.range 81).all fun k =>
  let P := (costs k).potential (S := fun _ => Fin 3) fun _ => facilities
  (Finset.univ.filter fun s => ∀ t, P t ≤ P s) ⊆
    Finset.univ.filter fun s => ((costs k).toGame (fun _ => Fin 3) fun _ => facilities).IsNash s

/-- Checked by the kernel: with equal payoffs for all, every profile is an equilibrium. If player 1
is indifferent, but player 0 wants the last leaf, then there are more equilibria than one. -/
example : (∀ q, (tree fun _ => true).IsSubgamePerfect (plan _ q)) ∧
    (Finset.univ.filter fun q => (tree fun n => n = 6).IsSubgamePerfect (plan _ q)).card = 6 := by
  decide +kernel

end GameTheoryTest
