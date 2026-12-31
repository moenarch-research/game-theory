/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import GameTheory.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Repeated games and the prisoner's dilemma

A game is played again and again. A strategy chooses an action after each finite history, and the
payoff is the discounted average `(1 - δ) ∑ₙ δⁿ uₙ` of the payoffs `uₙ` of the single rounds, for a
discount factor `0 ≤ δ < 1`.

* `Game.repeated`: the game that starts after a given history, again a `Game`.
* `Game.IsSubgamePerfect`: the strategies form a Nash equilibrium after every history.
* `PrisonersDilemma.isSubgamePerfect_grim_iff`: in the prisoner's dilemma with payoffs
  `T > R > P > S`, the grim trigger is subgame perfect iff `(T - R) / (T - P) ≤ δ`.
* `PrisonersDilemma.isNash_grim_iff`: the same bound decides if it is a Nash equilibrium.
* `PrisonersDilemma.isSubgamePerfect_alwaysDefect`: permanent defection is subgame perfect for every
  discount factor.

The grim trigger here cooperates as long as every past move was cooperation, the own moves included.
In some texts, such as Osborne's, this is called the modified grim trigger, and the grim trigger
looks at the moves of the opponent only. A pair of grim triggers of that kind is not subgame perfect
for any discount factor: after a defection of its own, a player would cooperate against an opponent
who defects.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, chapter 8
* M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004, chapter 14
* J. W. Friedman, *A non-cooperative equilibrium for supergames*, Review of Economic Studies 38
  (1971)
-/

@[expose] public section

namespace GameTheory

open Function Filter Topology

/-- If `v` bounds what is left to gain at each time, then it bounds the discounted sum. -/
private theorem tsum_discount_le {δ B : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u v : ℕ → ℝ}
    (hu : ∀ n, |u n| ≤ B) (hv : ∀ n, |v n| ≤ B) (h : ∀ n, u n + δ * v (n + 1) ≤ v n) :
    ∑' n, δ ^ n * u n ≤ v 0 := by
  have hgeom := summable_geometric_of_lt_one h0 h1
  have hsum : Summable fun n => δ ^ n * u n :=
    .of_norm_bounded (hgeom.mul_right B) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
      exact mul_le_mul_of_nonneg_left (hu n) (pow_nonneg h0 n)
  have hpart (n : ℕ) : ∑ k ∈ Finset.range n, δ ^ k * u k + δ ^ n * v n ≤ v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (h n) (pow_nonneg h0 n)]
  have hlim : Tendsto (fun n => δ ^ n * v n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => δ ^ n * B) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
      exact mul_le_mul_of_nonneg_left (hv n) (pow_nonneg h0 n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const B
  have := hsum.hasSum.tendsto_sum_nat.add hlim
  rw [add_zero] at this
  exact le_of_tendsto' this hpart

private theorem tsum_discount_eq {δ B : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u v : ℕ → ℝ}
    (hu : ∀ n, |u n| ≤ B) (hv : ∀ n, |v n| ≤ B) (h : ∀ n, u n + δ * v (n + 1) = v n) :
    ∑' n, δ ^ n * u n = v 0 := by
  refine le_antisymm (tsum_discount_le h0 h1 hu hv fun n => (h n).le) ?_
  have := tsum_discount_le h0 h1 (u := fun n => -u n) (v := fun n => -v n) (B := B)
    (by simpa using hu) (by simpa using hv) fun n => by linarith [h n]
  simp only [mul_neg, tsum_neg] at this
  linarith

section Repeated

variable {N : Type*} {S : N → Type*}

variable (S) in
/-- A strategy of player `i` in the repeated game: an action after each history. A history lists the
profiles that were played, with the last one first. -/
abbrev RepeatedStrategy (i : N) := List (∀ j, S j) → S i

/-- The history after `n` more rounds, if the players follow `σ` from the history `h` on. -/
def history (σ : ∀ i, RepeatedStrategy S i) (h : List (∀ j, S j)) : ℕ → List (∀ j, S j)
  | 0 => h
  | n + 1 => (fun i => σ i (history σ h n)) :: history σ h n

/-- The profile that is played in the `n`-th round from the history `h` on. -/
def play (σ : ∀ i, RepeatedStrategy S i) (h : List (∀ j, S j)) (n : ℕ) : ∀ j, S j :=
  fun i => σ i (history σ h n)

/-- The infinitely repeated game after the history `h`: the players choose strategies, and the
payoff is the discounted average of the payoffs from then on. -/
noncomputable def Game.repeated (G : Game N S ℝ) (δ : ℝ) (h : List (∀ j, S j)) :
    Game N (RepeatedStrategy S) ℝ where
  payoff i σ := (1 - δ) * ∑' n, δ ^ n * G.payoff i (play σ h n)

/-- The strategies form a Nash equilibrium of the repeated game after every history, whether they
lead to this history or not. -/
def Game.IsSubgamePerfect [DecidableEq N] (G : Game N S ℝ) (δ : ℝ)
    (σ : ∀ i, RepeatedStrategy S i) : Prop :=
  ∀ h, (G.repeated δ h).IsNash σ

end Repeated

/-- To cooperate or to defect. -/
inductive Action
  /-- to cooperate -/
  | cooperate
  /-- to defect -/
  | defect
  deriving DecidableEq, Fintype, Inhabited

/-- The payoffs of a prisoner's dilemma, `T > R > P > S`. The usual further condition
`2 * R > T + S` is not needed here. -/
structure PrisonersDilemma where
  /-- temptation: to defect against a cooperator -/
  T : ℝ
  /-- reward: both cooperate -/
  R : ℝ
  /-- punishment: both defect -/
  P : ℝ
  /-- the sucker's payoff: to cooperate against a defector -/
  S : ℝ
  /-- defection is better against a cooperator -/
  reward_lt : R < T
  /-- cooperation of both is better than defection of both -/
  punishment_lt : P < R
  /-- defection is better against a defector -/
  sucker_lt : S < P

namespace PrisonersDilemma

variable (D : PrisonersDilemma) {δ : ℝ}

/-- The payoff of a player, given the own action and that of the other player. -/
def reward : Action → Action → ℝ
  | .cooperate, .cooperate => D.R
  | .cooperate, .defect => D.S
  | .defect, .cooperate => D.T
  | .defect, .defect => D.P

/-- The game that is played in each round. For two players `0` and `1`, `i.rev` is the opponent of
`i`. -/
def game : Game (Fin 2) (fun _ => Action) ℝ where
  payoff i s := D.reward (s i) (s i.rev)

/-- Defection strictly dominates cooperation. -/
theorem isDominant_defect (i : Fin 2) : D.game.IsDominant i .defect := by
  intro b hb s
  obtain rfl : b = .cooperate := by cases b <;> simp_all
  have hne : i.rev ≠ i := by fin_cases i <;> decide
  simp only [game, update_self, update_of_ne hne]
  cases s i.rev
  · exact D.reward_lt
  · exact D.sucker_lt

/-- In a single round, defection of both is the only equilibrium. -/
theorem isNash_game_iff {s : Fin 2 → Action} : D.game.IsNash s ↔ s = fun _ => .defect :=
  Game.isNash_iff_of_isDominant D.isDominant_defect

/-- The only equilibrium of a single round is Pareto dominated by cooperation of both. -/
theorem paretoDominates : D.game.ParetoDominates (fun _ => .cooperate) (fun _ => .defect) :=
  ⟨fun _ => D.punishment_lt.le, 0, D.punishment_lt⟩

/-- A history is clean if nobody ever defected. -/
def Clean (h : List (Fin 2 → Action)) : Prop := ∀ s ∈ h, ∀ i, s i = .cooperate

instance (h : List (Fin 2 → Action)) : Decidable (Clean h) :=
  inferInstanceAs (Decidable (∀ s ∈ h, ∀ i, s i = .cooperate))

/-- The grim trigger: cooperate until somebody defects, and defect from then on. An own defection
counts too. -/
def grim : ∀ i : Fin 2, RepeatedStrategy (fun _ => Action) i :=
  fun _ h => if Clean h then .cooperate else .defect

/-- Defect always. -/
def alwaysDefect : ∀ i : Fin 2, RepeatedStrategy (fun _ => Action) i := fun _ _ => .defect

private noncomputable def bound (δ : ℝ) : ℝ :=
  (|D.T| + |D.R| + |D.P| + |D.S|) / (1 - δ)

private theorem abs_le_bound (h0 : 0 ≤ δ) (h1 : δ < 1) {c : ℝ}
    (hc : |c| ≤ |D.T| + |D.R| + |D.P| + |D.S|) : |c| ≤ D.bound δ ∧ |c / (1 - δ)| ≤ D.bound δ := by
  have hd : 0 < 1 - δ := by linarith
  refine ⟨hc.trans ?_, ?_⟩
  · rw [bound, le_div_iff₀ hd]
    nlinarith [abs_nonneg D.T, abs_nonneg D.R, abs_nonneg D.P, abs_nonneg D.S]
  · rw [abs_div, abs_of_pos hd, bound]
    exact div_le_div_of_nonneg_right hc hd.le

private theorem abs_reward_le (a b : Action) :
    |D.reward a b| ≤ |D.T| + |D.R| + |D.P| + |D.S| := by
  have h1 := abs_nonneg D.T
  have h2 := abs_nonneg D.R
  have h3 := abs_nonneg D.P
  have h4 := abs_nonneg D.S
  cases a <;> cases b <;> simp only [reward] <;> linarith

/-- What the grim trigger is worth after a history, without the factor `1 - δ`. -/
private noncomputable def worth (δ : ℝ) (h : List (Fin 2 → Action)) : ℝ :=
  (if Clean h then D.R else D.P) / (1 - δ)

private theorem abs_worth_le (h0 : 0 ≤ δ) (h1 : δ < 1) (h : List (Fin 2 → Action)) :
    |D.worth δ h| ≤ D.bound δ := by
  refine (D.abs_le_bound h0 h1 ?_).2
  split_ifs
  · exact D.abs_reward_le .cooperate .cooperate
  · exact D.abs_reward_le .defect .defect

private theorem abs_payoff_le (h0 : 0 ≤ δ) (h1 : δ < 1) (i : Fin 2) (s : Fin 2 → Action) :
    |D.game.payoff i s| ≤ D.bound δ := (D.abs_le_bound h0 h1 (D.abs_reward_le _ _)).1

private theorem clean_cons {s : Fin 2 → Action} {h : List (Fin 2 → Action)} {i : Fin 2} :
    Clean (s :: h) ↔ (s i = .cooperate ∧ s i.rev = .cooperate) ∧ Clean h := by
  simp only [Clean, List.forall_mem_cons]
  refine and_congr_left fun _ => ?_
  rw [Fin.forall_fin_two]
  fin_cases i
  · rfl
  · exact and_comm

/-- If both play the grim trigger after a clean history, then the average payoff is `R`; after any
other history it is `P`. -/
theorem payoff_grim (h0 : 0 ≤ δ) (h1 : δ < 1) (h : List (Fin 2 → Action)) (i : Fin 2) :
    (D.game.repeated δ h).payoff i grim = if Clean h then D.R else D.P := by
  have hd : 1 - δ ≠ 0 := by linarith
  have := tsum_discount_eq h0 h1 (u := fun n => D.game.payoff i (play grim h n))
    (v := fun n => D.worth δ (history grim h n)) (fun n => D.abs_payoff_le h0 h1 i _)
    (fun n => D.abs_worth_le h0 h1 _) fun n => by
      simp only [history, worth, clean_cons (i := i), game, play, grim]
      by_cases hc : Clean (history grim h n)
      · simp only [hc, ite_true, and_self, reward]
        field_simp
        ring
      · simp only [hc, ite_false, and_false, reward]
        field_simp
        ring
  simp only [Game.repeated, this, history, worth]
  exact mul_div_cancel₀ _ hd

/-- **The grim trigger, sufficient condition.** If `(T - R) / (T - P) ≤ δ < 1` then the grim trigger
is a subgame perfect equilibrium of the repeated prisoner's dilemma. -/
theorem isSubgamePerfect_grim (h1 : δ < 1) (hδ : (D.T - D.R) / (D.T - D.P) ≤ δ) :
    D.game.IsSubgamePerfect δ grim := by
  have hTP : 0 < D.T - D.P := by linarith [D.reward_lt, D.punishment_lt]
  have h0 : 0 ≤ δ := (div_nonneg (by linarith [D.reward_lt]) hTP.le).trans hδ
  rw [div_le_iff₀ hTP] at hδ
  have hd : 0 < 1 - δ := by linarith
  have hne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide
  intro h i τ
  rw [D.payoff_grim h0 h1]
  have := tsum_discount_le h0 h1
    (u := fun n => D.game.payoff i (play (update grim i τ) h n))
    (v := fun n => D.worth δ (history (update grim i τ) h n))
    (fun n => D.abs_payoff_le h0 h1 i _) (fun n => D.abs_worth_le h0 h1 _) fun n => by
      set k := history (update grim i τ) h n with hk
      simp only [history, ← hk, worth, clean_cons (i := i), game, play, update_self,
        update_of_ne (hne i)]
      by_cases hc : Clean k
      · cases hτ : τ k <;> simp [grim, hc, reward] <;> field_simp <;> nlinarith
      · cases hτ : τ k <;> simp [grim, hc, reward] <;> field_simp <;> nlinarith [D.sucker_lt]
  calc (1 - δ) * ∑' n, δ ^ n * D.game.payoff i (play (update grim i τ) h n)
      ≤ (1 - δ) * D.worth δ h := mul_le_mul_of_nonneg_left this hd.le
    _ = _ := by rw [worth, mul_div_cancel₀ _ hd.ne']

/-- **The grim trigger, necessary condition.** Already the Nash condition at the start of the game
needs `(T - R) / (T - P) ≤ δ`: otherwise it pays to defect from the first round on. -/
theorem le_of_isNash_grim (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : (D.game.repeated δ []).IsNash grim) : (D.T - D.R) / (D.T - D.P) ≤ δ := by
  have hd : 0 < 1 - δ := by linarith
  have hdev := h 0 (alwaysDefect 0)
  rw [D.payoff_grim h0 h1, ite_eq_left (by simp [Clean])] at hdev
  have key := tsum_discount_eq h0 h1
    (u := fun n => D.game.payoff 0 (play (update grim 0 (alwaysDefect 0)) [] n))
    (v := fun n => if n = 0 then D.T + δ * (D.P / (1 - δ)) else D.P / (1 - δ))
    (B := D.bound δ + D.bound δ) ?_ ?_ ?_
  · simp only [Game.repeated, key, ite_true] at hdev
    rw [div_le_iff₀ (by linarith [D.reward_lt, D.punishment_lt])]
    have : (1 - δ) * (D.T + δ * (D.P / (1 - δ))) = (1 - δ) * D.T + δ * D.P := by
      field_simp
    linarith
  · intro n
    have := D.abs_payoff_le h0 h1 0 (play (update grim 0 (alwaysDefect 0)) [] n)
    have h2 := (abs_nonneg _).trans this
    linarith
  · intro n
    have hP := D.abs_le_bound h0 h1 (D.abs_reward_le .defect .defect)
    have hT := D.abs_le_bound h0 h1 (D.abs_reward_le .defect .cooperate)
    simp only [reward] at hP hT
    split_ifs
    · refine (abs_add_le _ _).trans (add_le_add hT.1 ?_)
      rw [abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg (D.P / (1 - δ))]
    · linarith [(abs_nonneg _).trans hP.2]
  · intro n
    cases n with
    | zero => simp [game, play, history, alwaysDefect, grim, Clean, reward]
    | succ n =>
      have hc : ¬ Clean (history (update grim 0 (alwaysDefect 0)) [] (n + 1)) := by
        rw [history, clean_cons (i := 0)]
        simp [alwaysDefect]
      simp only [game, play, update_self, reward, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false, alwaysDefect]
      have : (0 : Fin 2).rev ≠ 0 := by decide
      rw [update_of_ne this, grim, ite_eq_right hc]
      simp only
      field_simp
      ring

/-- For `0 ≤ δ < 1`, the grim trigger is subgame perfect iff `(T - R) / (T - P) ≤ δ`. -/
theorem isSubgamePerfect_grim_iff (h0 : 0 ≤ δ) (h1 : δ < 1) :
    D.game.IsSubgamePerfect δ grim ↔ (D.T - D.R) / (D.T - D.P) ≤ δ :=
  ⟨fun h => D.le_of_isNash_grim h0 h1 (h []), D.isSubgamePerfect_grim h1⟩

/-- For `0 ≤ δ < 1`, the grim trigger is a Nash equilibrium of the whole game iff
`(T - R) / (T - P) ≤ δ`. -/
theorem isNash_grim_iff (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (D.game.repeated δ []).IsNash grim ↔ (D.T - D.R) / (D.T - D.P) ≤ δ :=
  ⟨D.le_of_isNash_grim h0 h1, fun h => D.isSubgamePerfect_grim h1 h []⟩

/-- Permanent defection is a subgame perfect equilibrium for every discount factor. -/
theorem isSubgamePerfect_alwaysDefect (h0 : 0 ≤ δ) (h1 : δ < 1) :
    D.game.IsSubgamePerfect δ alwaysDefect := by
  intro h i τ
  have hne : i.rev ≠ i := by fin_cases i <;> decide
  have hP := D.abs_le_bound h0 h1 (D.abs_reward_le .defect .defect)
  simp only [reward] at hP
  have hd : 0 < 1 - δ := by linarith
  have hstay : D.P + δ * (D.P / (1 - δ)) = D.P / (1 - δ) := by field_simp; ring
  have e := tsum_discount_eq h0 h1 (u := fun n => D.game.payoff i (play alwaysDefect h n))
    (v := fun _ => D.P / (1 - δ)) (fun n => D.abs_payoff_le h0 h1 i _) (fun _ => hP.2)
    fun n => hstay
  have l := tsum_discount_le h0 h1
    (u := fun n => D.game.payoff i (play (update alwaysDefect i τ) h n))
    (v := fun _ => D.P / (1 - δ)) (fun n => D.abs_payoff_le h0 h1 i _) (fun _ => hP.2)
    fun n => by
      refine (add_le_add_left ?_ _).trans hstay.le
      simp only [game, play, update_self, update_of_ne hne]
      cases τ (history (update alwaysDefect i τ) h n)
      · exact D.sucker_lt.le
      · exact le_rfl
  exact mul_le_mul_of_nonneg_left (l.trans e.ge) hd.le

end PrisonersDilemma

end GameTheory
