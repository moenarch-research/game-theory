/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import GameTheory
import Mathlib.Tactic.Linarith

/-! Worked examples: the usual two-player games, elimination, congestion, entry deterrence and the
repeated prisoner's dilemma. -/

namespace GameTheoryTest

open GameTheory Convexity

/-- A two-player game with two strategies each, from the four pairs of payoffs. `false` is the first
strategy (upper row, left column), `true` the second one. -/
def bimatrix {R : Type} (a b c d : R × R) : Game (Fin 2) (fun _ => Bool) R where
  payoff i s :=
    let u := match s 0, s 1 with
      | false, false => a
      | false, true => b
      | true, false => c
      | true, true => d
    if i = 0 then u.1 else u.2

/-! ### Prisoner's dilemma, stag hunt, matching pennies, battle of the sexes -/

/-- `false` is to cooperate. -/
def prisoners : Game (Fin 2) (fun _ => Bool) ℤ := bimatrix (2, 2) (0, 3) (3, 0) (1, 1)

/-- To defect is dominant, so it is the only equilibrium; all other profiles are Pareto optimal. -/
example : (∀ i, prisoners.IsDominant i true) ∧ (∀ s, prisoners.IsNash s ↔ s = ![true, true]) ∧
    ∀ s, prisoners.IsParetoOptimal s ↔ s ≠ ![true, true] := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  have : ∀ i b, b ≠ true → prisoners.StrictlyDominates i true b := by decide +kernel
  exact this

/-- `false` is to hunt the stag, `true` to hunt a hare. -/
def stagHunt : Game (Fin 2) (fun _ => Bool) ℤ := bimatrix (4, 4) (0, 3) (3, 0) (3, 3)

/-- Two equilibria, of which only the stag is Pareto optimal. Neither strategy dominates. -/
example : (∀ s, stagHunt.IsNash s ↔ s = ![false, false] ∨ s = ![true, true]) ∧
    (∀ s, stagHunt.IsParetoOptimal s ↔ s = ![false, false]) ∧
    ∀ i a b, ¬ stagHunt.StrictlyDominates i a b := by
  decide +kernel

/-- Matching pennies: player 0 wants equal sides, player 1 different ones. -/
def pennies : Game (Fin 2) (fun _ => Bool) ℝ := bimatrix (1, -1) (-1, 1) (-1, 1) (1, -1)

/-- The same with integer payoffs, to compute with. -/
def penniesInt : Game (Fin 2) (fun _ => Bool) ℤ := bimatrix (1, -1) (-1, 1) (-1, 1) (1, -1)

/-- Matching pennies has no equilibrium in pure strategies. -/
example : ∀ s, ¬ penniesInt.IsNash s := by decide +kernel

theorem isZeroSum_pennies : pennies.IsZeroSum := by
  intro s
  cases h0 : s 0 <;> cases h1 : s 1 <;> simp [pennies, bimatrix, h0, h1]

theorem matrixPayoff_pennies (x y : StdSimplex ℝ Bool) :
    matrixPayoff (fun a b => pennies.payoff 0 (pair (S := fun _ => Bool) a b)) x y =
      (2 * x.weights true - 1) * (2 * y.weights true - 1) := by
  have hx := x.total_of_fintype
  have hy := y.total_of_fintype
  simp only [Fintype.sum_bool] at hx hy
  obtain hx : x.weights false = 1 - x.weights true := by linarith
  obtain hy : y.weights false = 1 - y.weights true := by linarith
  simp only [matrixPayoff, Fintype.sum_bool, pennies, bimatrix, pair_zero, pair_one, hx, hy,
    ite_true]
  ring

/-- **The only equilibrium of matching pennies** in mixed strategies is to toss a fair coin. -/
theorem isNash_pennies_iff (σ : Fin 2 → StdSimplex ℝ Bool) :
    pennies.mixed.IsNash σ ↔ ∀ i, (σ i).weights true = 1 / 2 := by
  rw [← pair_eta σ, Game.isNash_pair_iff, Fin.forall_fin_two]
  simp only [isZeroSum_pennies.mixed.payoff_one, neg_le_neg_iff, Game.payoff_mixed_pair,
    matrixPayoff_pennies, pair_zero, pair_one]
  constructor
  · rintro ⟨h0, h1⟩
    have a := h0 (.single true)
    have b := h0 (.single false)
    have c := h1 (.single true)
    have d := h1 (.single false)
    simp only [StdSimplex.weights_single, Finsupp.single_eq_same, ne_eq,
      Bool.true_eq_false, not_false_eq_true, Finsupp.single_eq_of_ne] at a b c d
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    simp [h0, h1]

/-- It exists by the minimax theorem, and its value is zero. -/
example : ∃ σ, pennies.mixed.IsNash σ ∧ pennies.mixed.payoff 0 σ = 0 := by
  obtain ⟨σ, hσ⟩ := isZeroSum_pennies.exists_isNash
  refine ⟨σ, hσ, ?_⟩
  have h := (isNash_pennies_iff σ).mp hσ
  rw [← pair_eta σ, Game.payoff_mixed_pair, matrixPayoff_pennies, h 0]
  norm_num

/-- Battle of the sexes, with the mixed equilibrium 2/3, 1/3 next to the two pure ones. -/
def sexes : Game (Fin 2) (fun _ => Bool) ℚ := bimatrix (2, 1) (0, 0) (0, 0) (1, 2)

example : ∀ s, sexes.IsNash s ↔ s 0 = s 1 := by decide +kernel

/-- The distribution on `Bool` with weight `p` on `true`. -/
noncomputable def coin (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : StdSimplex ℚ Bool :=
  .duple true false h0 (sub_nonneg.mpr h1) (by ring)

/-- Player 0 takes the own favourite with probability 2/3, and so does player 1. -/
example : sexes.mixed.IsNash
    fun i => if i = 0 then coin (1 / 3) (by norm_num) (by norm_num)
      else coin (2 / 3) (by norm_num) (by norm_num) := by
  have sum (f : (Fin 2 → Bool) → ℚ) : ∑ s, f s =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
    rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← add_assoc]
    rfl
  rw [Game.isNash_mixed_iff]
  intro i a
  simp only [Game.payoff_mixed, expected, sum, Fin.prod_univ_two]
  fin_cases i <;> cases a <;>
    norm_num [sexes, bimatrix, coin, StdSimplex.duple, Function.update, Finsupp.single_apply]

/-! ### Elimination of dominated strategies -/

/-- A game in which the elimination takes three steps. The third row is bad for player 0. -/
def stepwise : Game (Fin 2) (fun _ => Fin 3) ℤ where
  payoff i s :=
    let u := ![![(1, 0), (1, 2), (0, 1)], ![(0, 3), (0, 1), (2, 0)], ![(-1, 0), (-1, 0), (-1, 0)]]
      (s 0) (s 1)
    if i = 0 then u.1 else u.2

/-- The stage in which the strategies in the finite sets `A` and `B` are left. -/
abbrev stage (A B : Finset (Fin 3)) : Fin 2 → Set (Fin 3) := fun i => {a | a ∈ (![A, B] i)}

/-- First the third row goes, then the third column, then the second row, then the first column. -/
theorem elimination_stepwise : stepwise.Elimination (stage {0} {1}) := by
  have full : (fun _ => Set.univ : Fin 2 → Set (Fin 3)) = stage .univ .univ := by
    funext i; fin_cases i <;> simp [stage]
  rw [Game.Elimination, full]
  refine .head (b := stage {0, 1} .univ) ?_ (.head (b := stage {0, 1} {0, 1}) ?_
    (.head (b := stage {0} {0, 1}) ?_ (.single ?_))) <;>
  · simp only [Game.EliminationStep, Game.DominatesIn, Set.subset_def, Set.mem_ofPred_eq]
    decide +kernel

/-- So the first row and the second column form the only equilibrium. -/
example (s : Fin 2 → Fin 3) : stepwise.IsNash s ↔ s = ![0, 1] := by
  refine Game.isNash_iff_of_solvable (d := (![0, 1] : Fin 2 → Fin 3)) ?_
  convert elimination_stepwise using 1
  funext i
  fin_cases i <;> ext <;> simp [stage]

/-- For the prisoners, defection is left after one step. -/
example : prisoners.Elimination fun _ => {true} := by
  refine .single ⟨fun _ _ _ => trivial, fun i b _ hb => ⟨true, trivial, ?_⟩⟩
  rw [Game.dominatesIn_univ]
  have : b = false := by cases b <;> simp_all
  subst this
  revert i
  decide +kernel

/-- With weak dominance equilibria can get lost: here `![false, false]` is an equilibrium in which
both use a weakly dominated strategy. -/
example : let G : Game (Fin 2) (fun _ => Bool) ℤ := bimatrix (1, 1) (0, 1) (1, 0) (2, 2)
    G.IsNash ![false, false] ∧ ∀ i, G.WeaklyDominates i true false ∧
      ¬ G.StrictlyDominates i true false := by
  decide +kernel

/-- A strategy can be strictly dominated by a mixed strategy without being dominated by a pure one:
the third row gives 1 everywhere, and the first two give 3 and 0 or 0 and 3. -/
def mixedDominance : Game (Fin 2) (fun _ => Fin 3) ℚ where
  payoff i s := if i = 0 then ![![3, 0, 0], ![0, 3, 3], ![1, 1, 1]] (s 0) (s 1) else 0

theorem strictlyDominatesMixed : mixedDominance.StrictlyDominatesMixed 0
    (.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) 2 := by
  intro s
  rw [Fin.sum_univ_three]
  have (a : Fin 3) : mixedDominance.payoff 0 (Function.update s 0 a) =
      ![![3, 0, 0], ![0, 3, 3], ![1, 1, 1]] a (s 1) := by
    simp [mixedDominance]
  rw [this, this, this]
  generalize s 1 = j
  fin_cases j <;> norm_num [StdSimplex.duple, Finsupp.single_apply]

example : ∀ a, ¬ mixedDominance.StrictlyDominates 0 a 2 := by decide +kernel

/-! ### Potentials and congestion -/

/-- The potential of a prisoner's dilemma from Monderer and Shapley (1996), section 2. -/
example : (bimatrix (1, 1) (9, 0) (0, 9) (6, 6) : Game _ _ ℤ).IsExactPotential
    fun s => if s 0 then (if s 1 then 0 else 3) else if s 1 then 3 else 4 := by
  unfold Game.IsExactPotential
  decide +kernel

/-- Their example of a game with the finite improvement property and without ordinal potential. -/
def fip : Game (Fin 2) (fun _ => Bool) ℤ := bimatrix (1, 0) (2, 0) (2, 0) (0, 1)

example : fip.FiniteImprovement :=
  Game.finiteImprovement_iff.mpr
    ⟨fun s => if s 0 then (if s 1 then 2 else 1) else if s 1 then 3 else 0, by
      unfold Game.IsGeneralizedOrdinalPotential; decide +kernel⟩

example : ¬ ∃ P : (Fin 2 → Bool) → ℤ, fip.IsOrdinalPotential P := by
  rintro ⟨P, hP⟩
  have h1 := (hP ![false, false] 0 true).mp (by decide +kernel)
  have h2 := (hP ![true, false] 1 true).mp (by decide +kernel)
  have h3 := (hP ![true, true] 0 false).mp (by decide +kernel)
  have h4 := (hP ![false, false] 1 true).not.mp (by decide +kernel)
  have e1 : Function.update ![false, false] 0 true = ![true, false] := by decide
  have e2 : Function.update ![true, false] 1 true = ![true, true] := by decide
  have e3 : Function.update ![true, true] 0 false = ![false, true] := by decide
  have e4 : Function.update ![false, false] 1 true = ![false, true] := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  omega

/-- Matching pennies has an improvement cycle, so it has no potential of any kind. -/
example : ¬ penniesInt.FiniteImprovement := fun h => by
  obtain ⟨t, -, ht⟩ := h.exists_isNash ![true, true]
  exact absurd ht (by revert t; decide +kernel)

/-- Four drivers and two roads: one costs 1 for each car on it, the other always costs 3. -/
def roads : Congestion (Fin 4) Bool ℤ := ⟨fun f k => if f then k else 3⟩

/-- In equilibrium three or two of them drive on the first road; three pay 3 each. -/
example : ∀ s : Fin 4 → Bool, (roads.toGame (fun _ => Bool) fun _ f => {f}).IsNash s ↔
    ({i | s i = true} : Finset (Fin 4)).card ∈ ({2, 3} : Finset ℕ) := by
  decide +kernel

/-- Rosenthal's potential by hand. If `k` of the drivers are on the first road, it is minus
`1 + 2 + … + k` for this road and minus `3` for each of the others. -/
example : ∀ s : Fin 4 → Bool, roads.potential (S := fun _ => Bool) (fun _ f => {f}) s =
    ![-12, -10, -9, -9, -10] (Fin.ofNat 5 ({i | s i = true} : Finset (Fin 4)).card) := by
  decide +kernel

/-- It is not the sum of what the drivers get: with all four on the first road each of them pays 4,
together 16, and the potential is -10. -/
example : ∑ i, (roads.toGame (fun _ => Bool) fun _ f => {f}).payoff i (fun _ => true) = -16 ∧
    roads.potential (S := fun _ => Bool) (fun _ f => {f}) (fun _ => true) = -10 := by
  decide +kernel

/-- Two players and three facilities, where a strategy uses two facilities, one or none. A facility
costs its number of users, the third one twice as much. -/
def triangle : Congestion (Fin 2) (Fin 3) ℤ := ⟨fun f k => if f = 2 then 2 * k else k⟩

/-- The facilities of a strategy. -/
def uses : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, ∅]

/-- If player 0 uses `{0, 1}` and player 1 uses `{1, 2}`, the loads are 1, 2 and 1. Player 0 pays
`1 + 2`, player 1 pays `2 + 2`, and the potential is minus `1 + (1 + 2) + 2`. A player who uses
nothing pays nothing. -/
example : List.ofFn (Congestion.load (N := Fin 2) (F := Fin 3) ![{0, 1}, {1, 2}]) = [1, 2, 1] ∧
    List.ofFn (fun i => (triangle.toGame (fun _ => Fin 3) fun _ => uses).payoff i ![0, 1])
      = [-3, -4] ∧
    triangle.potential (S := fun _ => Fin 3) (fun _ => uses) ![0, 1] = -6 ∧
    (triangle.toGame (fun _ => Fin 3) fun _ => uses).payoff 1 ![0, 2] = 0 := by
  decide +kernel

/-! ### Entry deterrence: a threat that is not credible -/

/-- Player 0 stays out (move 0) or enters (move 1). If 0 enters, player 1 shares the market (move 0)
or fights (move 1). -/
def entry : GameTree (Fin 2) ℤ :=
  .node 0 (k := 1) ![.leaf ![0, 2], .node 1 (k := 1) ![.leaf ![1, 1], .leaf ![-1, -1]]]

/-- Backward induction: 0 enters and 1 shares. -/
example : entry.outcome entry.backwardInduction = ![1, 1] := by decide +kernel

/-- The threat to fight keeps 0 out in a Nash equilibrium. It is not subgame perfect. -/
example : ∃ σ : entry.Profile, entry.IsNash σ ∧ entry.outcome σ = ![0, 2] ∧
    ¬ entry.IsSubgamePerfect σ := by
  decide +kernel

/-- There is exactly one subgame perfect equilibrium. -/
example : (Finset.univ.filter fun σ : entry.Profile => entry.IsSubgamePerfect σ).card = 1 ∧
    (Finset.univ.filter fun σ : entry.Profile => entry.IsNash σ).card = 2 := by
  decide +kernel

/-- A plan for both nodes: the move of 0 at the root and the move of 1 below. -/
def entryPlan (a b : Fin 2) : entry.Profile :=
  (a, fun j => j.cases ⟨⟩ fun j => j.cases (b, fun j => j.cases ⟨⟩ fun j => j.cases ⟨⟩
    fun j => j.elim0) fun j => j.elim0)

/-- From two plans `merge` takes the root move of player 0 and the answer of player 1. -/
example (σ : Fin 2 → entry.Profile) :
    (entry.merge σ).1 = (σ 0).1 ∧ ((entry.merge σ).2 1).1 = ((σ 1).2 1).1 := ⟨rfl, rfl⟩

/-- **The strategic form of entry deterrence** is the usual table. The move at the root in the plan
of player 1, and the answer in the plan of player 0, do not matter. -/
example : ∀ a b c d, List.ofFn (entry.strategicForm.payoff · ![entryPlan a b, entryPlan c d]) =
    ![![[0, 2], [0, 2]], ![[1, 1], [-1, -1]]] a d := by
  decide +kernel

/-- Its equilibria are to enter and to share, and to stay out and to threaten to fight. -/
example : ∀ a b c d, entry.strategicForm.IsNash ![entryPlan a b, entryPlan c d] ↔
    (a = 1 ∧ d = 0) ∨ (a = 0 ∧ d = 1) := by
  simp only [GameTree.isNash_strategicForm_iff]
  decide +kernel

/-- Two plans agree at the nodes of player 0 if the root move is the same, and differ only there if
the answer is the same. -/
example (a b c d : Fin 2) : (entry.AgreesAt 0 (entryPlan a b) (entryPlan c d) ↔ a = c) ∧
    (entry.DiffersOnlyAt 0 (entryPlan a b) (entryPlan c d) ↔ b = d) := by
  refine ⟨⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun j => ?_⟩⟩, ?_⟩
  · refine j.cases trivial fun j => j.cases ⟨fun h => absurd h (by decide), fun j => ?_⟩
      fun j => j.elim0
    exact j.cases trivial fun j => j.cases trivial fun j => j.elim0
  · revert a b c d
    decide +kernel

/-! ### The repeated prisoner's dilemma -/

/-- The payoffs 3, 2, 1, 0. -/
def standard : PrisonersDilemma :=
  ⟨3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-- The grim trigger works from the discount factor 1/2 on. -/
example (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    standard.game.IsSubgamePerfect δ PrisonersDilemma.grim ↔ 1 / 2 ≤ δ := by
  rw [standard.isSubgamePerfect_grim_iff h0 h1]
  norm_num [standard]

/-- Permanent defection is played in every round, whatever happened before, and gives 1 on average.
-/
example (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (h : List (Fin 2 → Action)) (i : Fin 2) :
    (∀ n, play PrisonersDilemma.alwaysDefect h n = fun _ => .defect) ∧
      (standard.game.repeated δ h).payoff i PrisonersDilemma.alwaysDefect = 1 := by
  refine ⟨fun _ => rfl, ?_⟩
  change (1 - δ) * ∑' n, δ ^ n * (1 : ℝ) = 1
  simp only [mul_one, tsum_geometric_of_lt_one h0 h1]
  exact mul_inv_cancel₀ (by linarith)

/-- For the discount factor 1/4 permanent defection is an equilibrium and the grim trigger is not.
-/
example : standard.game.IsSubgamePerfect (1 / 4) PrisonersDilemma.alwaysDefect ∧
    ¬ standard.game.IsSubgamePerfect (1 / 4) PrisonersDilemma.grim := by
  refine ⟨standard.isSubgamePerfect_alwaysDefect (by norm_num) (by norm_num), ?_⟩
  rw [standard.isSubgamePerfect_grim_iff (by norm_num) (by norm_num)]
  norm_num [standard]

/-- With the payoffs 4, 3, 1, 0 the bound is 1/3. -/
example (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (⟨4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩ : PrisonersDilemma).game.IsSubgamePerfect δ
      PrisonersDilemma.grim ↔ 1 / 3 ≤ δ := by
  rw [PrisonersDilemma.isSubgamePerfect_grim_iff _ h0 h1]
  norm_num

end GameTheoryTest
