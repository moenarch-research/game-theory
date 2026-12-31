# game-theory

[![CI](https://github.com/moenarch-research/game-theory/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/game-theory/actions/workflows/ci.yml)

Strategic, extensive and repeated games with their equilibria, in Lean 4 on top of Mathlib.

## Contents

| Module | What it covers |
| --- | --- |
| [`GameTheory.Basic`](GameTheory/Basic.lean) | strategic games, best responses, Nash equilibria, dominance, Pareto optimality |
| [`GameTheory.Elimination`](GameTheory/Elimination.lean) | iterated elimination of strictly dominated strategies: it keeps the equilibria, and its order does not matter |
| [`GameTheory.Mixed`](GameTheory/Mixed.lean) | mixed strategies on Mathlib’s `StdSimplex`; equilibria through pure deviations and through supports |
| [`GameTheory.ZeroSum`](GameTheory/ZeroSum.lean) | von Neumann’s minimax theorem for matrices; equilibria of zero-sum games |
| [`GameTheory.Potential`](GameTheory/Potential.lean) | potential games and improvement paths; Rosenthal’s theorem on congestion games |
| [`GameTheory.Extensive`](GameTheory/Extensive.lean) | finite game trees with perfect information: one-shot deviations, backward induction, Zermelo’s theorem |
| [`GameTheory.Repeated`](GameTheory/Repeated.lean) | repeated games with discounting; the grim trigger in the prisoner’s dilemma |

For example:

```lean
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
rev = "v0.1.0"
```

Then `import GameTheory`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Nash’s theorem, that every finite game has an equilibrium in mixed strategies, is not proved. It needs a fixed point theorem such as Brouwer’s or Kakutani’s, which Mathlib does not have. Existence is proved for zero-sum games, for games with a potential, and for finite trees.

Iterated elimination uses dominance by pure strategies, while Osborne and Rubinstein also allow dominance by mixed ones. Dominance by mixed strategies is defined, and strategies dominated in this way are not used in a mixed equilibrium.

Extensive games are finite trees with perfect information, without chance moves. What is called Zermelo’s theorem here is the modern version for such trees. Zermelo’s paper of 1913 is about chess, with possibly infinite plays, and about the number of moves needed to force a win. For repeated games there is no folk theorem. The grim trigger here reacts to every past defection, also to the player’s own. Some texts call this the modified grim trigger. The version that looks only at the opponent’s moves is not subgame perfect for any discount factor; a test proves this.

Cooperative games and games with incomplete information are not covered.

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

The tests include matching pennies with its only equilibrium, the stag hunt, the battle of the sexes, entry deterrence and a congestion game. They count the equilibria of all 256 games with two players, two strategies each and payoffs 0 and 1, and of 256 small trees, and compare the numbers with those of a separate implementation.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994
* M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Mathematische Annalen 100 (1928)
* J. F. Nash, *Non-cooperative games*, Annals of Mathematics 54 (1951)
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
