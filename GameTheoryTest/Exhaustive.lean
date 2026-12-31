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

/-- Checked by the kernel: with equal payoffs for all, every profile is an equilibrium. If player 1
is indifferent, but player 0 wants the last leaf, then there are more equilibria than one. -/
example : (∀ q, (tree fun _ => true).IsSubgamePerfect (plan _ q)) ∧
    (Finset.univ.filter fun q => (tree fun n => n = 6).IsSubgamePerfect (plan _ q)).card = 6 := by
  decide +kernel

end GameTheoryTest
