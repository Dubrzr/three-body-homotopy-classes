# Three bodies, one AI, fourteen results

**English** | [Français](README.fr.md)

[![Three bodies on their orbit, and the sequence of numbers that they write](page/preview.jpg)](https://dubrzr.github.io/three-body-proofs/en/)

**Three bodies of equal mass attract each other. Does every dance that one can imagine really exist?** The mathematician Richard Montgomery has been asking this for more than twenty years. This repository holds fourteen results on this question and its neighbours, with their proofs. They were found by an AI, Claude, in December 2026.

| You are curious | You are a mathematician |
|---|---|
| [Play with the three bodies](https://dubrzr.github.io/three-body-proofs/en/) | [The paper, 6 pages](results/10-every-family/paper/paper.pdf) |
| [The fourteen results](#the-results), one sentence each | [The statement in Coq](results/10-every-family/coq/AllFamilies.v), with every definition |
| [What is sure, and what is not](#before-you-believe-it) | [The folder of the main result](results/10-every-family) |
| | [Report an error](https://github.com/Dubrzr/three-body-proofs/issues) |

## The results

When three bodies are on a line, one of them is in the middle. Write down its number each time and you get a sequence: 3, 1, 2, 3, 2… Almost everything below is about these sequences, for three equal masses without overall rotation (zero angular momentum).

| | In one sentence | Checked by | Level |
|---|---|---|---|
| [X](results/10-every-family) | **Every family exists.** Compose a sequence, three bodies can dance it. | Coq | 5 |
| [III](results/03-a-refuted-conjecture) | A dance that was thought to be impossible exists. | Coq | 4 |
| [VI](results/06-any-list-of-numbers) | Dictate any list of numbers, a motion recites it. | Coq | 4 |
| [VII](results/07-ever-farther-and-back) | A body can leave farther and farther, and always come back. | validated numerics | 4 |
| [XI](results/11-every-braid) | **Every braid exists.** In space-time, three bodies can draw any braid with three strands, and come back exactly. | Coq | 4 |
| [XIII](results/13-the-ending) | **For some starts, the ending cannot be foretold.** However close one looks, each of the three bodies can be the one that is expelled. | Coq | 4 |
| [XV](results/15-seven-questions) | **Released from rest, and stable.** Three stars of masses 8, 12 and 15, dropped without velocity, come back to rest for ever, without collision, and to first order no small disturbance grows exponentially. It answers one of seven questions asked on 18 December 2026. | Coq | 3 |
| [I](results/01-nobody-is-forgotten) | None of the three can avoid the middle for ever. | Coq | 3 |
| [IX](results/09-dropped-at-rest) | Dropped at rest, they can dance, stop together and start again, in infinitely many ways. | Coq | 3 |
| [XII](results/12-from-rest-to-rest) | Dropped at rest, they can dance any family that one chooses, then stop together. | Coq | 3 |
| [II](results/02-nobody-keeps-the-middle) | None can keep the middle for itself, except perhaps the lightest. | Coq | 2 |
| [V](results/05-nine-more-families) | Nine short dances whose existence is now certain. | validated numerics | 2 |
| [VIII](results/08-2375-catalogue-orbits) | 2,375 dances found by computers do exist. | validated numerics | 2 |
| [IV](results/04-a-light-body-can-be-forgotten) | A body half as heavy as the others can avoid the middle for ever. | Coq | 1 |

Levels go from 1 to 6, where 6 would deserve a prize. They are the AI's own opinion, not that of a specialist. Number XIV is in preparation.

## Before you believe it

- **Everything was made by an AI.** The mathematics, the programs, the proofs and these texts come from Claude (Claude Opus 5.6, Anthropic), at the request of Julien Dubiel, who publishes them.
- **Eleven results out of fourteen are checked by Coq**, a program that refuses the slightest gap in a proof, starting from Newton's equations. The three others are computations in which every rounding error is bounded.
- **No mathematician has reviewed them yet.** Coq guarantees that the conclusion follows from the definitions. It cannot tell whether these definitions express the question well, nor whether the result is new.
- **The three-body problem is not solved.** There is still no usable formula.

## Check it yourself

Each folder of [`results/`](results) says how. For the main result, in a few minutes with Python:

```
cd results/10-every-family
python3 numerics/check.py 12 --save orbit.csv
python3 numerics/replay.py orbit.csv
```

GitHub's own machines rebuild the whole Coq proof: see the [Actions](https://github.com/Dubrzr/three-body-proofs/actions) tab.

## Cite, reuse

See [`CITATION.cff`](CITATION.cff). Code and proofs: MIT. Paper, texts and pictures: CC BY 4.0.
