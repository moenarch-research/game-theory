# game-theory

[![CI](https://github.com/moenarch-research/game-theory/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/game-theory/actions/workflows/ci.yml)

Strategic, extensive and repeated games with their equilibria, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/game-theory/)** · [all definitions and theorems](https://moenarch-research.github.io/game-theory/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`GameTheory.Basic`](GameTheory/Basic.lean) | strategic games, best responses, Nash equilibria, dominance, Pareto optimality |
| [`GameTheory.Elimination`](GameTheory/Elimination.lean) | iterated elimination of strictly dominated strategies: it keeps the equilibria, and its order does not matter |
| [`GameTheory.Mixed`](GameTheory/Mixed.lean) | mixed strategies on Mathlib’s `StdSimplex`; equilibria through pure deviations and through supports |
| [`GameTheory.Nash`](GameTheory/Nash.lean) | Nash’s theorem: every finite game has an equilibrium in mixed strategies; symmetric equilibria of symmetric games |
| [`GameTheory.FixedPoint.Kuhn`](GameTheory/FixedPoint/Kuhn.lean) | Kuhn’s lemma, a form of Sperner’s lemma for cubical grids, with parity |
| [`GameTheory.FixedPoint.Brouwer`](GameTheory/FixedPoint/Brouwer.lean) | Brouwer’s fixed point theorem for compact convex sets in finite dimension |
| [`GameTheory.Simplex`](GameTheory/Simplex.lean) | probability distributions on a finite type as a compact convex set |
| [`GameTheory.ZeroSum`](GameTheory/ZeroSum.lean) | von Neumann’s minimax theorem for matrices; equilibria of zero-sum games |
| [`GameTheory.Potential`](GameTheory/Potential.lean) | potential games and improvement paths; Rosenthal’s theorem on congestion games |
| [`GameTheory.Extensive`](GameTheory/Extensive.lean) | finite game trees with perfect information: one-shot deviations, backward induction, Zermelo’s theorem |
| [`GameTheory.Repeated`](GameTheory/Repeated.lean) | repeated games with discounting; the grim trigger in the prisoner’s dilemma |

For example:

```lean
theorem Game.exists_isNash_mixed [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (G : Game N S ℝ) :
    ∃ σ, G.mixed.IsNash σ

theorem FixedPoint.exists_fixedPoint [FiniteDimensional ℝ E] (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x

theorem GameTree.isSubgamePerfect_backwardInduction (t : GameTree N R) :
    t.IsSubgamePerfect t.backwardInduction

theorem Game.IsZeroSum.exists_isNash [∀ i, Nonempty (S i)] (h : G.IsZeroSum) :
    ∃ σ, G.mixed.IsNash σ

theorem Congestion.isExactPotential [Fintype F] (use : ∀ i, S i → Finset F) :
    (C.toGame S use).IsExactPotential (C.potential use)

theorem PrisonersDilemma.isSubgamePerfect_grim_iff (h0 : 0 ≤ δ) (h1 : δ < 1) :
    D.game.IsSubgamePerfect δ grim ↔ (D.T - D.R) / (D.T - D.P) ≤ δ
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "GameTheory"
git = "https://github.com/moenarch-research/game-theory"
rev = "v0.2.0"
```

Then `import GameTheory`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Nash’s theorem is about finitely many players with finitely many strategies each, and real payoffs. The proof does not compute an equilibrium. Equilibria in pure strategies are proved to exist for games with a potential and for finite trees. There is no existence theorem for infinite sets of strategies; a test shows a game with infinitely many strategies that has no equilibrium, neither in pure strategies nor in mixed strategies that use finitely many of them. Symmetric games are those in which all players have the same strategies and can be exchanged. Nash proved more: every finite game has an equilibrium that is invariant under all symmetries of the game, also under those that rename strategies. That theorem is not here.

Brouwer’s theorem is proved because Nash’s theorem needs it and Mathlib v4.37.1 does not have it. Kakutani’s theorem for set-valued maps and theorems for spaces of infinite dimension are not here.

Iterated elimination uses dominance by pure strategies, while Osborne and Rubinstein also allow dominance by mixed ones. Dominance by mixed strategies is defined, and strategies dominated in this way are not used in a mixed equilibrium.

Extensive games are finite trees with perfect information, without chance moves. What is called Zermelo’s theorem here is the modern version for such trees. Zermelo’s paper of 1913 is about chess, with possibly infinite plays, and about the number of moves needed to force a win. For repeated games there is no folk theorem. The grim trigger here reacts to every past defection, also to the player’s own. Some texts call this the modified grim trigger. The version that looks only at the opponent’s moves is not subgame perfect for any discount factor; a test proves this.

Cooperative games and games with incomplete information are not covered.

## Related work

Nash’s theorem has been proved in Lean 4 before, and so has Brouwer’s. These projects have proofs of Nash’s theorem:

* [math-xmum/Brouwer](https://github.com/math-xmum/Brouwer): Scarf’s theorem, from it Brouwer’s theorem for simplices and their products, and from that Nash’s theorem. [Arthur742Ramos/dependent-nash-equilibrium-lean](https://github.com/Arthur742Ramos/dependent-nash-equilibrium-lean) builds on its fixed point theorem.
* [elazarg/GameTheory](https://github.com/elazarg/GameTheory): a much larger library, with Nash’s theorem by Kakutani’s theorem, correlated and sequential equilibria, stochastic games, mechanism design and results on complexity.
* [GameTheoryLib/GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib): also much larger, with Nash’s theorem, continuous games, dynamic games and control, mean field games and coalitional games.
* [LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics): follows textbooks of microeconomics, among them Osborne and Rubinstein, with existence of equilibria for compact convex sets of strategies by Kakutani’s theorem.

And these have fixed point theorems:

* [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4): Brouwer’s theorem by a cubical form of Sperner’s lemma after Kuhn, the route taken here too, and Kakutani’s theorem.
* [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point): Brouwer’s theorem by an analytic proof and by Sperner’s lemma and the lemma of Knaster, Kuratowski and Mazurkiewicz, and the theorems of Kakutani and Schauder.
* [aizelin/kakutani](https://github.com/aizelin/kakutani): the theorems of Brouwer and Kakutani, with applications to general equilibrium in economics. Brouwer’s theorem for the simplex is taken over from math-xmum/Brouwer.

This library is small and depends on Mathlib only. The proofs of Kuhn’s lemma, Brouwer’s theorem and Nash’s theorem were written for it and take no code from these projects.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests include all mixed equilibria of matching pennies, of rock, paper, scissors and of the battle of the sexes, the stag hunt, entry deterrence and a congestion game. They count the equilibria of all 256 games with two players, two strategies each and payoffs 0 and 1, and of 256 small trees, and compare the numbers with those of a separate implementation.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994
* M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen 100 (1928)
* J. F. Nash, *Equilibrium points in n-person games*, Proceedings of the National Academy of Sciences 36 (1950)
* J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54 (1951)
* N. Ham, *Notions of anonymity, fairness and symmetry for finite strategic-form games*, arXiv:1311.4766
* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Mathematische Annalen 71 (1911)
* E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes*, Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg 6 (1928)
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM Journal of Research and Development 4 (1960)
* M. Sion, *On general minimax theorems*, Pacific Journal of Mathematics 8 (1958)
* E. Zermelo, *Über eine Anwendung der Mengenlehre auf die Theorie des Schachspiels*, Proceedings of the Fifth International Congress of Mathematicians (1913)
* U. Schwalbe and P. Walker, *Zermelo and the early history of game theory*, Games and Economic Behavior 34 (2001)
* H. W. Kuhn, *Extensive games and the problem of information*, in: Contributions to the Theory of Games II, Annals of Mathematics Studies 28 (1953)
* I. Gilboa, E. Kalai and E. Zemel, *On the order of eliminating dominated strategies*, Operations Research Letters 9 (1990)
* D. Monderer and L. S. Shapley, *Potential games*, Games and Economic Behavior 14 (1996)
* R. W. Rosenthal, *A class of games possessing pure-strategy Nash equilibria*, International Journal of Game Theory 2 (1973)
* J. W. Friedman, *A non-cooperative equilibrium for supergames*, Review of Economic Studies 38 (1971)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
