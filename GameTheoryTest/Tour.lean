/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import GameTheory

/-!
# Two prisoners

Two people are suspected of a robbery and are questioned in separate rooms. Each can stay silent
or confess. If both are silent, the police can prove little, and each gets one year in prison. If
both confess, each gets two years. If only one confesses, that one goes free, and the other gets
three years.

Each of them can reason like this. “If the other one is silent, I go free by confessing. If the
other one confesses, I save a year by confessing.” So both confess and spend two years in prison,
although one year was possible for both.

**Game theory** studies situations in which the result for each depends on what all do. A **game**
has players, a set of strategies for each player, and a payoff for each player that depends on all
the choices. Here the payoffs are years in prison, counted as negative numbers.
-/

namespace GameTheoryTest.Tour

open GameTheory Convexity Function

inductive Answer | silent | confess
  deriving DecidableEq, Fintype

open Answer

/-- Player `i` does `s i`, and the other player does `s i.rev`. -/
def prisoners : Game (Fin 2) (fun _ => Answer) ℤ where
  payoff i s := match s i, s i.rev with
    | silent, silent => -1
    | silent, confess => -3
    | confess, silent => 0
    | confess, confess => -2

/-!
A profile of strategies is a **Nash equilibrium** if no player can gain by changing the own
strategy alone. In the library this is `Game.IsNash`. An arrow in the picture is a change by which
one player gains. All arrows lead to the corner where both confess, and none leads away from it.

```figure
ss (0,0) "1, 1"
cs (1.4,0) "0, 3"
sc (0,1) "3, 0"
cc (1.4,1) "2, 2" .accent
ss -> cs
ss -> sc
cs -> cc
sc -> cc
caption: The years in prison of the first and of the second prisoner. On the right the first one
confesses, below the second one. Arrows to the right are changes by the first, arrows down by the
second.
```
-/

/-- That both confess is the only equilibrium. -/
example : ∀ s, prisoners.IsNash s ↔ s = fun _ => confess := by decide +kernel

/-- But if both were silent, both would be better off. -/
example : prisoners.ParetoDominates (fun _ => silent) (fun _ => confess) := by
  unfold Game.ParetoDominates
  decide +kernel

/-!
So an equilibrium need not be good for the players. It is only stable.

# A penalty kick has no such corner

A player shoots a penalty, to the left or to the right. The goalkeeper cannot wait and has to
choose a side too. If the two choose different sides, the ball goes in. If both choose the left,
the ball is saved. If both choose the right, where this shooter is better, it still goes in half
of the time. The payoff of the shooter is the chance of a goal. The payoff of the keeper is minus
that chance.
-/

inductive Side | left | right
  deriving DecidableEq, Fintype

open Side

/-- The chance of a goal: first the side of the shooter, then that of the keeper. -/
def goal : Side → Side → ℚ
  | left, left => 0
  | right, right => 1 / 2
  | _, _ => 1

/-- Player 0 is the shooter, player 1 is the keeper. -/
def penalty : Game (Fin 2) (fun _ => Side) ℚ where
  payoff i s := if i = 0 then goal (s 0) (s 1) else -goal (s 0) (s 1)

/-!
Now the arrows run in a circle. Whatever the two do, one of them would rather have done something
else.

```figure
ll (0,0) "0"
rl (1.4,0) "1"
rr (1.4,1) "1/2"
lr (0,1) "1"
ll -> rl
rl -> rr
rr -> lr
lr -> ll
caption: The chance of a goal. In the right column the shooter goes right, in the lower row the
keeper goes right. The shooter makes the horizontal changes, the keeper the vertical ones.
```
-/

example : ∀ s, ¬ penalty.IsNash s := by decide +kernel

/-!
# The way out is to be unpredictable

A shooter who is known to shoot to the right is easy to deal with. So good players mix. A **mixed
strategy** gives a probability to each strategy, and the payoff is then the expected payoff. In
the library `penalty.mixed` is the same game with mixed strategies.

Let both choose the right side with probability 2/3. This is an equilibrium.
-/

/-- Right with probability 2/3, left with probability 1/3. -/
noncomputable def mix : StdSimplex ℚ Side :=
  .duple right left (s := 2 / 3) (t := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)

/-- If one of the two uses `mix`, then the chance of a goal is 2/3, whichever side the other one
chooses. -/
theorem payoff_against_mix (i : Fin 2) (a : Side) :
    penalty.mixed.payoff i (update (fun _ => mix) i (.single a)) =
      if i = 0 then 2 / 3 else -(2 / 3) := by
  have sum (f : (Fin 2 → Side) → ℚ) : ∑ s, f s =
      f ![left, left] + f ![left, right] + f ![right, left] + f ![right, right] := by
    rw [← (piFinTwoEquiv fun _ => Side).symm.sum_comp, Fintype.sum_prod_type]
    have h : (Finset.univ : Finset Side) = {left, right} := by decide
    simp only [h, Finset.sum_pair (by decide : left ≠ right), ← add_assoc]
    rfl
  rw [Game.payoff_mixed, expected, sum]
  fin_cases i <;> cases a <;> norm_num [penalty, goal, mix, StdSimplex.duple,
    Fin.prod_univ_two, Finsupp.single_apply, update]

example : penalty.mixed.IsNash fun _ => mix := by
  refine Game.isNash_mixed_iff_support.mpr fun i a _ b => ?_
  rw [payoff_against_mix, payoff_against_mix]

/-!
This may be surprising. The shooter is better on the right, but in equilibrium scores no more
often there than on the left: 2/3 of the time on each side. The reason is that the keeper guards
the better side more often. If one side still brought more goals, the shooter would use only that
side.

That is a general rule, `Game.isNash_mixed_iff_support`: in an equilibrium, all strategies that a
player uses with positive probability are equally good against what the others do, and none is
better.

The picture shows the best answers. The shooter goes right as long as the keeper goes right less
than 2/3 of the time. The keeper goes right as soon as the shooter goes right more than 2/3 of the
time. The two lines cross at one point.

![The best answers of shooter and keeper cross at one point](docs/penalty.svg)

# Every finite game has an equilibrium

Was it luck that the penalty kick has an equilibrium in mixed strategies? No. John Nash proved in
1950 that every game has one, if there are finitely many players and each has finitely many
strategies, and at least one. The payoffs can be any real numbers.
-/

variable {N : Type} [Fintype N] [DecidableEq N] {S : N → Type} [∀ i, Fintype (S i)]

example [∀ i, Nonempty (S i)] (G : Game N S ℝ) : ∃ σ, G.mixed.IsNash σ :=
  G.exists_isNash_mixed

/-!
If all players are in the same position, then in some equilibrium all use the same mixed strategy.
-/

example {A : Type} [Fintype A] [Nonempty A] (G : Game N (fun _ => A) ℝ)
    (h : G.IsSymmetric) : ∃ τ : StdSimplex ℝ A, G.mixed.IsNash fun _ => τ :=
  h.exists_isNash_mixed

/-!
Finiteness matters. Let two players name a natural number each, and let the larger one win. Then
there is no equilibrium in pure strategies, since whoever has not won could have named a larger
number. Mixing does not help here. Against a mix of finitely many numbers one wins for certain with
a number that is larger than all of them. A test of the library proves that there is no
equilibrium of this kind either, for the game in which the loser pays 1 to the winner.
-/

def larger : Game (Fin 2) (fun _ => ℕ) ℤ where
  payoff i s := if s i.rev < s i then 1 else 0

example : ¬ ∃ s, larger.IsNash s := by
  rintro ⟨s, h⟩
  have wins (i : Fin 2) : s i.rev < s i := by
    have hne : i.rev ≠ i := by revert i; decide
    have := h i (s i.rev + 1)
    by_contra hlt
    simp [larger, update_of_ne hne, hlt] at this
  exact lt_asymm (wins 0) (wins 1)

/-!
# Why: a map that must leave a point where it is

Take any profile of mixed strategies and improve it a little: every player gives more weight to
the strategies that are better than the own average. This gives a new profile, and it depends
continuously on the old one. A profile that does not change is an equilibrium. So the question is
whether this map has a **fixed point**.

Brouwer's theorem says that it has. A continuous map of a set into itself has a fixed point, if
the set is nonempty, closed, bounded and convex, and the space has finite dimension. In the
library “closed and bounded” is written as `IsCompact`.
-/

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) {f : E → E}
    (hf : ContinuousOn f K) (hmaps : Set.MapsTo f K K) : ∃ x ∈ K, f x = x :=
  FixedPoint.exists_fixedPoint hne hK hconv hf hmaps

/-!
Mathlib does not have this theorem, so it is proved here, by counting. The points of a fine grid
get colours that say in which direction the map moves them. A lemma of Kuhn,
`FixedPoint.kuhn_parity`, says that the number of small simplices with all colours is odd, if the
colours obey a rule at the border of the grid. So it is not zero. In such a simplex the map moves
the points only a little, and the finer the grid, the less.

The proof shows that an equilibrium exists. It does not say how to find it.

# If the prisoners meet again

Back to the two prisoners. Suppose that they get into the same situation again and again, and that
each round counts `δ` times as much as the one before, for some `δ` between 0 and 1. Then silence
can be kept up by a threat: “I am silent as long as nobody has ever confessed. After that I always
confess.” This strategy is called the **grim trigger**.

The threat works if the future counts enough. For these payoffs that means `δ ≥ 1/2`. Below, `T`
is the payoff of the one who confesses alone, `R` that for silence, `P` that if both confess, and
`S` that of the one who is silent alone. **Subgame perfect** means that after every history of
moves, also after a confession, nobody gains by leaving the plan.
-/

def years : PrisonersDilemma where
  T := 0; R := -1; P := -2; S := -3
  reward_lt := by norm_num
  punishment_lt := by norm_num
  sucker_lt := by norm_num

example (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    years.game.IsSubgamePerfect δ PrisonersDilemma.grim ↔ 1 / 2 ≤ δ := by
  rw [years.isSubgamePerfect_grim_iff h0 h1]
  norm_num [years]

/-!
The library also has von Neumann's minimax theorem for zero-sum games (`bilinear_minimax`), games
on trees (`GameTree.backwardInduction`), and congestion games, in which for example drivers choose
between roads. If these are finite, they have a pure equilibrium (`Congestion.exists_isNash`).
-/

end GameTheoryTest.Tour
