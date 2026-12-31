/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import GameTheory

/-! For the central definitions a case where they hold and one where they fail, models for the
hypotheses of the main theorems, and counterexamples that show which hypotheses are needed. -/

namespace GameTheoryTest

open GameTheory Convexity

/-- The first number is the payoff of player 0, the second that of player 1. -/
def game (u : Bool → Bool → ℤ × ℤ) : Game (Fin 2) (fun _ => Bool) ℤ where
  payoff i s := if i = 0 then (u (s 0) (s 1)).1 else (u (s 0) (s 1)).2

/-- Player 0 is indifferent, player 1 likes `true`. -/
def lazy : Game (Fin 2) (fun _ => Bool) ℤ := game fun _ b => (0, if b then 1 else 0)

/-! ### Equilibria and dominance -/

/-- An equilibrium that is not strict, and a profile that is no equilibrium. -/
example : lazy.IsNash ![true, true] ∧ ¬ lazy.IsStrictNash ![true, true] ∧
    ¬ lazy.IsNash ![true, false] := by
  refine ⟨by decide +kernel, fun h => ?_, by decide +kernel⟩
  exact absurd (h 0 false (by decide)) (by decide +kernel)

/-- `![false, false]` is a strict equilibrium of a coordination game. -/
example : (game fun a b => if a = b then (1, 1) else (0, 0)).IsStrictNash ![false, false] := by
  unfold Game.IsStrictNash
  decide +kernel

/-- A best response depends on the strategy of the other player only. -/
example : let G := game fun a b => if a = b then (1, 1) else (0, 0)
    G.IsBestResponse 0 ![true, false] false ∧ ¬ G.IsBestResponse 0 ![true, false] true := by
  unfold Game.IsBestResponse
  decide +kernel

/-- Weak dominance needs a case in which it is better: a strategy does not weakly dominate itself or
one that is always equally good. -/
example : ¬ lazy.WeaklyDominates 0 true false ∧ ¬ lazy.WeaklyDominates 1 true true ∧
    lazy.WeaklyDominates 1 true false := by
  decide +kernel

/-! ### Elimination -/

/-- Finiteness is needed in the elimination theorem. A single player gets the number that he or she
names. Every number is dominated by the next one. If all but 0 are removed, then 0 becomes an
equilibrium of what remains. -/
def greedy : Game Unit (fun _ => ℕ) ℕ := ⟨fun _ s => s ()⟩

example : greedy.Elimination (fun _ => {0}) ∧ greedy.IsNashIn (fun _ => {0}) (fun _ => 0) ∧
    ¬ greedy.IsNash fun _ => 0 := by
  refine ⟨.single ⟨fun _ _ _ => trivial, fun _ b _ _ => ⟨b + 1, trivial, fun s _ => ?_⟩⟩,
    ⟨fun _ => rfl, fun _ b hb => ?_⟩, fun h => ?_⟩
  · simp [greedy]
  · obtain rfl : b = 0 := hb
    simp [greedy]
  · simpa [greedy] using h () 1

/-- A stage that is reduced, and one that is not. -/
example : (game fun a b => if a = b then (1, 1) else (0, 0)).IsReduced (fun _ => Set.univ) ∧
    ¬ lazy.IsReduced (fun _ => Set.univ) := by
  constructor
  · rintro i b - ⟨a, -, h⟩
    rw [Game.dominatesIn_univ] at h
    revert i a b
    decide +kernel
  · refine fun h => h 1 false trivial ⟨true, trivial, ?_⟩
    rw [Game.dominatesIn_univ]
    decide +kernel

/-! ### Zero-sum games -/

example : (game fun a b => if a = b then (1, -1) else (-1, 1)).IsZeroSum ∧ ¬ lazy.IsZeroSum := by
  unfold Game.IsZeroSum
  decide +kernel

/-- In games that are not zero-sum, equilibria can differ in payoff, and their strategies cannot be
exchanged. -/
example : let G := game fun a b => if a = b then (if a then (2, 2) else (1, 1)) else (0, 0)
    G.IsNash ![false, false] ∧ G.IsNash ![true, true] ∧
      G.payoff 0 ![false, false] ≠ G.payoff 0 ![true, true] ∧ ¬ G.IsNash ![false, true] := by
  decide +kernel

/-- The value of the matrix `(1, 0), (0, 1)` is 1/2: the minimax theorem is about mixed strategies,
as with pure ones the row player can guarantee only 0 and the column player must allow 1. -/
example : ∃ x y : StdSimplex ℝ Bool,
    (∀ y', matrixPayoff (fun a b => if a = b then (1 : ℝ) else 0) x y' = 1 / 2) ∧
      ∀ x', matrixPayoff (fun a b => if a = b then (1 : ℝ) else 0) x' y = 1 / 2 := by
  let c : StdSimplex ℝ Bool := .duple true false (s := 1 / 2) (t := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have ht : c.weights true = 1 / 2 := by simp [c]
  have hf : c.weights false = 1 / 2 := by simp [c]
  refine ⟨c, c, fun y => ?_, fun x => ?_⟩
  · have := y.total_of_fintype
    simp only [Fintype.sum_bool] at this
    simp only [matrixPayoff, Fintype.sum_bool, ht, hf]
    simp only [ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false]
    linarith
  · have := x.total_of_fintype
    simp only [Fintype.sum_bool] at this
    simp only [matrixPayoff, Fintype.sum_bool, ht, hf]
    simp only [ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false]
    linarith

/-! ### Trees -/

/-- Player 0 stops or goes on; then player 1 chooses between two leaves. Nobody gets the same from
two leaves, so there are no ties. -/
def picks : GameTree (Fin 2) ℕ :=
  .node 0 (k := 1) ![.leaf ![1, 5], .node 1 (k := 1) ![.leaf ![2, 3], .leaf ![0, 4]]]

theorem noTies_picks : picks.NoTies := by
  refine ⟨fun i j hij u hu v hv => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all [GameTree.leaves, Fin.exists_fin_two]
    · rcases hv with rfl | rfl <;> simp
    · rcases hu with rfl | rfl <;> simp
  · refine j.cases trivial fun j => j.cases ?_ fun j => j.elim0
    refine ⟨fun i j hij u hu v hv => ?_, fun j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [GameTree.leaves]
    · exact j.cases trivial fun j => j.cases trivial fun j => j.elim0

/-- So the profile found by backward induction is the only subgame perfect one. Player 1 would take
the second leaf, so player 0 stops with payoff 1. -/
example : (∀ σ, picks.IsSubgamePerfect σ ↔ σ = picks.backwardInduction) ∧
    picks.outcome picks.backwardInduction = ![1, 5] :=
  ⟨fun _ => ⟨fun h => h.eq_backwardInduction noTies_picks,
    fun h => h ▸ picks.isSubgamePerfect_backwardInduction⟩, by decide +kernel⟩

/-- With ties there can be several subgame perfect equilibria. -/
example : let t : GameTree (Fin 2) ℕ := .node 0 (k := 1) ![.leaf ![1, 0], .leaf ![1, 1]]
    (Finset.univ.filter fun σ : t.Profile => t.IsSubgamePerfect σ).card = 2 := by
  decide +kernel

/-- Three matches; the players take one or two in turn, and who takes the last match wins. Payoff 1
is a win. -/
def matches3 : GameTree (Fin 2) ℕ :=
  let win (i : Fin 2) : GameTree (Fin 2) ℕ := .leaf fun j => if j = i then 1 else 0
  let one (i : Fin 2) : GameTree (Fin 2) ℕ := .node i (k := 0) fun _ => win i
  let two (i : Fin 2) : GameTree (Fin 2) ℕ := .node i (k := 1) ![one i.rev, win i]
  .node 0 (k := 1) ![two 1, one 1]

/-- The second player can force a win. -/
example : matches3.Guarantees 1 {u | u 1 = 1} ∧ ¬ matches3.Guarantees 0 {u | u 0 = 1} := by
  have h1 : matches3.Guarantees 1 {u | u 1 = 1} := by
    unfold matches3
    refine GameTree.guarantees_node_iff.mpr (.inr ⟨by decide, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · refine GameTree.guarantees_node_iff.mpr (.inl ⟨rfl, 1, ⟨⟩, fun _ _ => ?_⟩)
      simp [GameTree.outcome]
    · refine GameTree.guarantees_node_iff.mpr (.inl ⟨rfl, 0, ⟨⟩, fun _ _ => ?_⟩)
      simp [GameTree.outcome]
  refine ⟨h1, fun h0 => GameTree.guarantees_zero_iff.mp h0 ?_⟩
  obtain ⟨σ, hσ⟩ := h1
  refine ⟨σ, fun τ hτ => ?_⟩
  have h2 := hσ τ hτ
  have hle : ∀ τ : matches3.Profile, matches3.outcome τ 0 + matches3.outcome τ 1 = 1 := by
    decide +kernel
  have h3 := hle τ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at h2 ⊢
  omega

/-- Of several best moves backward induction takes the first one. -/
example : GameTree.argmax ![1, 3, 3, 0] = 1 ∧ GameTree.argmax ![2, 2] = 0 ∧
    GameTree.argmax ![0, 1, 2] = 2 := by decide

/-! ### Weights -/

/-- `(1/3, 2/3)` are the weights of a distribution. `(2, -1)` has a negative weight, and `(1, 1)`
has the wrong sum. -/
example : ![1 / 3, 2 / 3] ∈ simplex (Fin 2) ∧ ![2, -1] ∉ simplex (Fin 2) ∧
    ![1, 1] ∉ simplex (Fin 2) := by
  refine ⟨⟨fun i => ?_, by norm_num⟩, fun h => ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num
  · have := h.1 1
    norm_num at this
  · have := h.2
    norm_num at this

/-- Between distributions and weights one can go in both directions without loss. -/
example (x : StdSimplex ℝ (Fin 2)) : ofSimplex _ (mem_simplex x) = x := by
  ext i
  rfl

example (f : Fin 2 → ℝ) (hf : f ∈ simplex (Fin 2)) : ⇑(ofSimplex f hf).weights = f := rfl

/-- All weight on one element gives the lottery that is certain of it. -/
example (i : Fin 2) (h : Pi.single i 1 ∈ simplex (Fin 2)) :
    ofSimplex (Pi.single i 1) h = .single i := by
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-! ### Repeated games -/

/-- A history with a defection is not clean, whoever defected. -/
example : PrisonersDilemma.Clean [] ∧
    ¬ PrisonersDilemma.Clean [fun _ => .cooperate, ![.cooperate, .defect]] ∧
    ¬ PrisonersDilemma.Clean [![.defect, .cooperate]] := by
  decide +kernel

/-- If both follow the grim trigger then they cooperate in the first three rounds, and after a
defection they do not. -/
example : (∀ n < 3, play PrisonersDilemma.grim [] n = fun _ => .cooperate) ∧
    ∀ n < 3, play PrisonersDilemma.grim [![.defect, .cooperate]] n = fun _ => .defect := by
  decide +kernel

/-- The other version of the grim trigger, which looks at the moves of the opponent only. -/
def opponentGrim : ∀ i : Fin 2, RepeatedStrategy (fun _ => Action) i :=
  fun i h => if ∀ s ∈ h, s i.rev = .cooperate then .cooperate else .defect

/-- It is not subgame perfect for any discount factor. After a defection of player 1, player 0
defects, and player 1 would cooperate once more. -/
example (D : PrisonersDilemma) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ¬ D.game.IsSubgamePerfect δ opponentGrim := by
  intro h
  have hdev := h [![.cooperate, .defect]] 1 fun _ => .defect
  have hu (n : ℕ) : δ ^ n * D.game.payoff 1 (play opponentGrim [![.cooperate, .defect]] n) =
      δ ^ n * D.P + if n = 0 then D.S - D.P else 0 := by
    cases n with
    | zero => simp [PrisonersDilemma.game, play, history, opponentGrim, PrisonersDilemma.reward]
    | succ n =>
      have h2 : ∀ n, ![Action.defect, .cooperate] ∈
          history opponentGrim [![.cooperate, .defect]] (n + 1) := by
        intro n
        induction n with
        | zero => decide +kernel
        | succ n ih => exact List.mem_cons_of_mem _ ih
      have h3 : ∀ n, ![Action.cooperate, .defect] ∈
          history opponentGrim [![.cooperate, .defect]] n := by
        intro n
        induction n with
        | zero => simp [history]
        | succ n ih => exact List.mem_cons_of_mem _ ih
      have e1 : play opponentGrim [![.cooperate, .defect]] (n + 1) 1 = .defect :=
        ite_eq_right fun hc => absurd (hc _ (h2 n)) (by decide)
      have e0 : play opponentGrim [![.cooperate, .defect]] (n + 1) 0 = .defect :=
        ite_eq_right fun hc => absurd (hc _ (h3 (n + 1))) (by decide)
      have hr : (1 : Fin 2).rev = 0 := by decide
      simp [PrisonersDilemma.game, hr, e0, e1, PrisonersDilemma.reward]
  have hv (n : ℕ) : δ ^ n * D.game.payoff 1 (play (Function.update opponentGrim 1 fun _ => .defect)
      [![.cooperate, .defect]] n) = δ ^ n * D.P := by
    have h3 : ![Action.cooperate, .defect] ∈
        history (Function.update opponentGrim 1 fun _ => .defect) [![.cooperate, .defect]] n := by
      induction n with
      | zero => simp [history]
      | succ n ih => exact List.mem_cons_of_mem _ ih
    have e0 : play (Function.update opponentGrim 1 fun _ => .defect)
        [![.cooperate, .defect]] n 0 = .defect :=
      ite_eq_right fun hc => absurd (hc _ h3) (by decide)
    have e1 : play (Function.update opponentGrim 1 fun _ => .defect)
        [![.cooperate, .defect]] n 1 = .defect := by simp [play]
    have hr : (1 : Fin 2).rev = 0 := by decide
    simp [PrisonersDilemma.game, hr, e0, e1, PrisonersDilemma.reward]
  have hsum : Summable fun n => δ ^ n * D.P := (summable_geometric_of_lt_one h0 h1).mul_right _
  simp only [Game.repeated, hu, hv] at hdev
  rw [hsum.tsum_add (hasSum_ite_eq 0 _).summable, tsum_ite_eq] at hdev
  nlinarith [D.sucker_lt]

end GameTheoryTest
