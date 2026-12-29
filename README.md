# Blackwell

**Blackwell determinacy implies AD**

Author: J. P. Aguilera

This repository contains a formal proof of the following theorem, which confirms a conjecture of Martin from the 1990s:

> **Theorem (ZF).** If every binary Blackwell game has a value, then the Axiom of Determinacy (AD) holds.

Blackwell games are infinite, two-player, zero-sum games of slightly imperfect information. In a binary Blackwell game, two players choose a bit simultaneously in each of the rounds
0, 1, 2, …, and then both bits are revealed. A (mixed, behavioral) strategy assigns
probabilities to the two bits after each finite history. Player I wins if the play belongs to a
given payoff set *E*. The game has a value if both players can approximate the same probability that player I wins.
Binary Blackwell determinacy, BD for short, says that this is so for every set *E* ⊆ (2 × 2)^ω.

Infinite games of this kind were introduced by Blackwell (1969), and AD by Mycielski and Steinhaus (1962). Vervoort introduced the axiom
of Blackwell determinacy and posed the problem of its relation to AD (Vervoort 1996, Section 4).
Martin proved that AD implies Blackwell determinacy, and conjectured the converse (see Löwe
2002, p. 51; Löwe 2004, Conjecture 2.6; Ikegami and Woodin, Conjecture 1). Martin, Neeman and
Vervoort proved that the two axioms are equivalent in L(ℝ) and in particular equiconsistent. The theorem above is the converse in ZF,
for the formulation of Blackwell determinacy given below. This formulation is slightly different from the usual one and works well in ZF alone, without assuming any form of the Axiom of Choice. It is equivalent to the usual one if one defines the probability measures for Borel sets with Borel codes, and to the usual definition if one assumes Countable Choice for sets of reals (which, by the theorem, follows from Blackwell Determinacy).

Partial progress was made by Löwe, who reduced AD to a certain choice principle over ZF + DC + Bl-AD, and Ikegami-Woodin, who proved the corresponding equivalence for games on reals over ZF + DC.

For background on infinite games, see Martin's unpublished book *Determinacy of Infinitely Long
Games*. Its Section 2.4 is about Blackwell games.

The Lean code was written in December 2026 with the AI assistant Claude (Anthropic), under the author's direction.
The sections from "What is proved" to "References" were written by Claude.

## About and future plans

Only the Lean formalization of the theorem is included here. A manuscript containing a detailed and legible account of the proof is in progress and will be released in the near future.

The proof is from November 2026. It builds on ideas of Foster-Hart, Shmaya, and Martin-Neeman-Vervoort.

Although not formalized here, the proof is local and also translates to a procedure for recovering pure strategies for Gale-Stewart games from mixed strategies. This is of independent interest for game-theoretic and computability-theoretic reasons, and in particular yields the following theorem:

> **Theorem (Second-Order Arithmetic).** If every binary Blackwell game with Borel payoff has a value, then every Borel Gale-Stewart game is determined.

By a theorem of Friedman (1971), second-order arithmetic does not prove that every Borel Gale-Stewart game is determined. Hence it does not prove that every binary Blackwell game with Borel payoff has a value.

## What is proved

`Blackwell/MainTheorem.lean` contains two forms of the theorem.

- `determinacyStatement`: every model of ZF + BD satisfies AD. 
- `zf_derives_determinacy`: ZF formally derives the first-order sentence "BD → AD". This follows from the first form by the completeness theorem.

Only the three standard
axioms of Lean are used. One of them, `Classical.choice`, belongs to Lean's own logic. It does not
provide any object of the models of ZF that the theorem is about.

## What to read

A proof checked by Lean is only as good as the statement. To judge the statement, read
`Blackwell/Internal.lean` and `Blackwell/BlackwellGames.lean`, which define all notions, and
`Blackwell/Statement.lean`, which states the theorem. The language is in `Blackwell/Language.lean`
and the axioms of ZF are in `Blackwell/ZF.lean`. All notions are defined inside a model of ZF.

The probability of a closed set *F* is the infimum over *m* of the probability that the first *m*
rounds agree with a member of *F*. The inner probability of *E* is the supremum of the probabilities
of its closed subsets. The outer probability of *E* is one minus the inner probability of its
complement.

| Notion | Lean | Comments |
|---|---|---|
| BD | `BlackwellDet`, `BlackwellIn` | The lower value is sup inf of the inner probability of *E*, and the upper value is inf sup of the outer probability; BD says that they agree. This is the axiom Bl-AD of Löwe (2004), §2, except that the inner and outer probabilities there come from Borel measures. The two versions are not compared in Lean |
| Values | `IsLowerValue`, `IsUpperValue` | Proved: they exist and are unique for every *E*, and the lower value is at most the upper value (`existsUnique_lowerValue`, `existsUnique_upperValue`, `lowerValue_le_upperValue`). As a test, the game that I wins if the first two bits are equal has value 1/2 (`official_half`) |
| Real numbers | `IsRealField` | Any complete ordered field of the model. Proved: every model of ZF has one (`exists_realField_of_ZF`) |
| AD | `AD`, `Determined` | Games of length ω with moves in ω. Strategies are functions on all finite sequences; their values where the other player moves play no role. Proved: the players cannot both have winning strategies (`determined_exclusive`) |
| ZF | `ZF` | Proved: it has the same models as the axioms of ZF in the Foundation library (`ToFoundation.models_ZF`, `models_ZF_of_foundation`) |

The theorems on values, and `determined_exclusive`, are in `Blackwell/DefinitionChecks.lean`. For the
form `zf_derives_determinacy`, `Blackwell/Sentences.lean` writes BD and AD as first-order sentences
and proves that they have the intended meaning.

## Main steps of the proof

Each step is proved in an arbitrary model of ZF + BD.

- Alternating games with moves 0 and 1 have values for randomized strategies, because Blackwell games
  simulate them (`Alternating.lean`).
- These values are 0 or 1. This is the zero–one law of Martin and Vervoort (`ZeroOne.lean`). So one of
  the players has a randomized strategy that is nearly optimal.
- BD is applied to a second game, in which one player supplies all bits of a play of the original
  game and the other player forecasts them. The forecaster has a good response to each opponent, and
  hence by BD one strategy that is good against all opponents (`Response.lean`, `Comparison.lean`).
- Testing this one strategy against every prescribed sequence of bits gives a winning strategy
  without randomization in the original game (`Forecasting.lean`). The method is due to Shmaya.
- Coding natural numbers by blocks of bits gives AD (`Integers.lean`).

## Layout

| Path | Purpose |
|---|---|
| `Blackwell/` | Definitions and proofs |
| `Blackwell.lean` | Root file; imports every file in `Blackwell/` |
| `scripts/check.sh` | Runs all verification checks |
| `scripts/CheckAxioms.lean` | Finds incomplete proofs and unauthorized axioms |
| `scripts/kernel_check.sh` | Checks the main theorem again with two independent kernels |
| `scripts/Closure.lean` | Lists what the main theorem depends on |
| `scripts/statement.sha256` | Fingerprints of the files that state the main theorem |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build settings and pinned versions |
| `.github/workflows/` | Runs the checks on GitHub |

## Building

Install [Lean](https://lean-lang.org/install/), then run in this folder:

```bash
lake exe cache get              # download prebuilt Mathlib files
LAKE_NO_CACHE=1 lake build      # compile the project
```

The first build also compiles the parts of Foundation that the project uses, which can take a while.
`LAKE_NO_CACHE=1` makes Lean compile Foundation from its source code instead of looking for a
prebuilt copy to download.

## Verification checks

```bash
LAKE_NO_CACHE=1 bash scripts/check.sh
```

The checks fail if:

1. a file in `Blackwell/` is not imported by `Blackwell.lean`, and so would not be compiled;
2. a file that determines what the main theorem says differs from the recorded version;
3. a library is not at the version pinned in `lake-manifest.json`, or one of its source files was
   edited or added;
4. the project does not compile, or a proof uses `sorry`;
5. any declaration depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`;
6. the main theorem, with everything it depends on, is not accepted by two separate proof checkers
   that start from an empty environment, or the option that switches off proof checking occurs in the
   project.

No check can tell whether the definitions mean what they should. That needs a human reader.

## Pinned versions

| What | Version |
|---|---|
| Lean | v4.37.0 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | v4.37.0 |
| [Foundation](https://github.com/FormalizedFormalLogic/Foundation) | commit `551b8952f7be7e6abb31ff3bcde462cd7fef871f` |

Mathlib provides first-order formulas and their truth in a structure. Foundation, by Shogo Saitou,
Mashū Noguchi and contributors, provides set theory inside models of ZF and the completeness theorem.

## References

- David Blackwell, *Infinite G_δ-games with imperfect information*, Zastosowania Matematyki 10
  (1969), 99–101.
- Dean P. Foster and Sergiu Hart, *Forecast hedging and calibration*, Journal of Political Economy 129
  (2021), 3447–3490. `Blackwell/Mixture.lean` adapts their way of randomizing between two neighboring
  forecasts on a grid (Section 1.2).
- Harvey M. Friedman, *Higher set theory and mathematical practice*, Annals of Mathematical Logic 2
  (1971), 325–357.
- David Gale and F. M. Stewart, *Infinite games with perfect information*, in Contributions to the
  Theory of Games II, Princeton University Press, 1953, 245–266.
- Daisuke Ikegami and W. Hugh Woodin, *The axiom of real determinacy and the axiom of real Blackwell
  determinacy*, Annals of Pure and Applied Logic 177 (2026), no. 8, 103762. Numbers refer to
  [arXiv:2510.11034v3](https://arxiv.org/abs/2510.11034v3).
- Benedikt Löwe, *Consequences of the Axiom of Blackwell Determinacy*, Irish Mathematical Society
  Bulletin 49 (2002), 43–69. [Text](https://www.irishmathsoc.org/bull49/S4901.pdf).
- Benedikt Löwe, *The simulation technique and its applications to infinitary combinatorics under the
  axiom of Blackwell determinacy*, Pacific Journal of Mathematics 214 (2004), 335–358. Cited for the
  axiom Bl-AD and for Martin's conjecture; the results of the paper are not used.
- Donald A. Martin, *The determinacy of Blackwell games*, Journal of Symbolic Logic 63 (1998),
  1565–1581.
- Donald A. Martin, *Determinacy of Infinitely Long Games*, unpublished book, draft of November 2020.
  [Text](https://www.math.ucla.edu/~dam/D.A._Martin_Determinacy_of_Infinitely_Long_Games.pdf).
- Donald A. Martin, Itay Neeman and Marco Vervoort, *The strength of Blackwell determinacy*, Journal
  of Symbolic Logic 68 (2003), 615–636.
- Jan Mycielski and Hugo Steinhaus, *A mathematical axiom contradicting the axiom of choice*, Bulletin
  de l'Académie Polonaise des Sciences 10 (1962), 1–3.
- Eran Shmaya, *Many inspections are manipulable*, Theoretical Economics 3 (2008), 367–382. The use
  of the forecasting game follows the proof of Theorem 1 there (Section 5).
- Marco R. Vervoort, *Blackwell games*, in Statistics, Probability and Game Theory: Papers in Honor of
  David Blackwell, IMS Lecture Notes–Monograph Series 30, 1996, 369–390.
  [arXiv:math/9604208](https://arxiv.org/abs/math/9604208).
- Marco R. Vervoort, *Games, Walks and Grammars: Problems I've Worked On*, dissertation, University of
  Amsterdam, 2000.

## Copyright

Copyright © 2026 J. P. Aguilera. All rights reserved.

This notice applies only to the files in this repository. The project depends on the libraries Mathlib
and Foundation, which belong to their respective authors and are licensed under the
[Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). They are not included here: Lean
downloads them, together with the libraries that they use in turn, and each comes with its own
license.

A later version of this code will eventually be released under a more permissive license.