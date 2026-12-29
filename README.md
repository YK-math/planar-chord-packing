# Exponentially many separated planar convex bodies with the same chord measure at large exponents

Lean 4 proofs that, for large chord exponents `q`, the planar chord measure (and more generally the planar `L_p`
chord measure, for any fixed real `p`) does not determine an origin-symmetric convex body, in a quantitative form: one
measure with a positive real-analytic density can belong to at least `exp(c √q)` smooth bodies whose shapes are at mutual
distance of order `1/q`, even after rotations and reflections. The accompanying paper is not included here and has not
been posted yet.
**The theorems listed below are proved without further hypotheses.** They are lower bounds for the number of solutions,
and no explicit values are given for the constants or for the threshold on `q`.

## Results

For a planar convex body `K` with the origin in its interior, let `F_{p,q}(K)` be the image under the Gauss map of the measure
`2 ⟨x, ν(x)⟩^(1-p) (∫_K |x - y|^(q-3) dy) dH¹(x)` on the boundary. For `p = 1` this is a constant multiple of the
chord measure of Lutwak, Xi, Yang and Zhang. The *distance of two shapes* is the Hausdorff distance after both bodies
have been rescaled to outer radius one, minimised over all rotations and reflections.

| Lean theorem (`PlanarPacking.`) | Statement |
|---|---|
| `exists_smooth_separated_solutions` | For every real `p` and all large real `q` there is one even, positive, real-analytic density on the circle that is `F_{p,q}` of at least `exp(c₁ √q)` origin-symmetric bodies. Their boundaries are smooth with positive curvature, they are `C/q`-round, and the distances of their shapes lie between `c₂/q` and `C/q`. |
| `exists_open_separated` | The same number and the same separation hold for every even measure on the circle in a weakly open neighbourhood of a measure with equal masses at equally spaced directions. The number of directions is at most `C √q`. Here the bodies need not be smooth. |
| `smooth_of_chordMeasure_eq` | For `q > 3`, an origin-symmetric body for which `F_{p,q}` has a smooth positive density has a smooth boundary with positive curvature. |
| `SeparatedSolutions.lpChordMeasure_eq` | The bodies also have the same `L_p` chord measure in the usual normalisation, which is `q(q-1)/(2π)` times `F_{p,q}`. |
| `SeparatedSolutions.recovery` | If a procedure sees data whose law depends on the body only through `F_{p,q}` and reports `r` candidates, then for one of the `L` solutions it finds a candidate within `c/(3q)` with probability at most `min(1, r/L)`. |
| `SeparatedSolutions.expected_error` | For a single estimate the expected error is, for one of the solutions, at least `(c/(3q)) (1 - 1/L)`. |

The constants depend on `p`.

## Relation to earlier work

- **E. Lutwak, D. Xi, D. Yang and G. Zhang**, *Chord measures in integral geometry and their Minkowski problems*
  ([arXiv:2502.08082](https://arxiv.org/abs/2502.08082)), introduce the chord measures, prove existence for the
  Minkowski problem, and ask about uniqueness.
- **H. Li, Y. Wan and Y. Zhang** ([arXiv:2611.34385](https://arxiv.org/abs/2611.34385)) and **Y. Liu, X. Lu and Q. Sun**
  ([arXiv:2611.36482](https://arxiv.org/abs/2611.36482)) prove Brunn–Minkowski inequalities and uniqueness for ranges of
  small `q`.
- **E. Badalov**, *Nonuniqueness for chord and higher-dimensional intersection measures*
  ([doi:10.6084/m9.figshare.35232295](https://doi.org/10.6084/m9.figshare.35232295)), shows that in the plane, for `p = 1`
  and all `q` above about `5.881`, two origin-symmetric rectangles that are not translates of each other have the same
  chord measure. **That uniqueness fails for large `q` is therefore known.** The two rectangles are congruent.
- **K. Yang and X. Ma**, *Angular concavity and the range of supercritical Minkowski problems*
  ([hexagon:2612.09466](https://hexagonmath.org/abs/2612.09466)), construct in dimension `n`, for every chord exponent
  above `n + 1` and all small `p ≥ 0`, positive smooth even densities with at least `2^n - 1` symmetric solutions, counted
  in fixed coordinates. In the plane these are three solutions for every `q > 3`. **That smooth positive even densities
  can have several solutions is therefore known for these `p`.** The results here concern a number of planar solutions that
  grows with `q`, counts congruent solutions once, and includes a lower bound for their distance.
- **Y. Li** ([arXiv:2304.12714](https://arxiv.org/abs/2304.12714)) shows non-uniqueness for negative `p` in a range of
  small `q`. **M. Novaga and A. Stancu** ([arXiv:2612.07474](https://arxiv.org/abs/2612.07474)) obtain many solutions of
  the planar logarithmic Minkowski problem, which concerns a different measure.

A limited search in December 2026 (arXiv, OpenAlex, zbMATH, figshare, Hexagon, Palomar, GitHub and the web, but not
MathSciNet) found no earlier statement of an exponential number of solutions, or of a separation of order `1/q`, for
chord measures. This does not establish priority.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `potential q K x` | `∫_K ‖x - y‖^(q-3) dy` |
| `gaussMap K x` | the outer unit normal at `x` where it is unique, and `0` elsewhere |
| `chordMeasure p q K` | `F_{p,q}(K)`, a measure on the plane carried by the unit circle |
| `lpChordMeasure p q K` | the same measure in the usual normalisation, with `(2q/π)` times the dual quermassintegral of order `q - 1` |
| `outerRadius K`, `innerRadius K` | radius of the smallest disc about the origin containing `K`, and of the largest one contained in `K` |
| `shapeDist K L` | distance of the shapes |
| `equalMass N M` | mass `M` at each of the directions `jπ/N`, `0 ≤ j < 2N` |
| `circleMeasure g` | the measure with density `g` with respect to the angle |
| `SeparatedSolutions p q c C μ K` | the bodies `K i` are symmetric solutions for `μ`, `C/q`-round, with distances between `c/q` and `C/q` |
| `SmoothPositivelyCurved K` | the boundary has a `C^∞` parametrisation by the outer normal, with positive speed (the radius of curvature) |

`innerRadius` and `outerRadius` are the best radii of discs with centre at the origin. For origin-symmetric bodies these are
also the inradius and the circumradius.

## Method

- **Words and polygons.** Blocks of eight equally spaced normals are split into groups `(2,3,3)` or `(3,2,3)`, one block for
  each letter of a binary word. The number of normals is of order `√q`. For each word there is a family of polygons with
  three parameters for each group of three normals and two for each group of two.
  (`Words.lean`, `Geom.lean`, `Frame.lean`, `Cover.lean`, `LocalHyp.lean`)
- **Edge masses.** When `q (π/N)²` is large, the masses of the edges converge, uniformly in the word and in the number of
  groups, to explicit integrals that involve only the group of the edge.
  (`Energy.lean`, `LocalDom.lean`, `LocalLim.lean`, `LocalInt.lean`, `LocalVal.lean`, `Mass.lean`, `Uniform.lean`)
- **Equal masses.** The limiting system has a nondegenerate zero for each group. Brouwer's fixed point theorem, which is
  proved here, gives for each word a polygon with equal masses. (`Root.lean`, `Brouwer.lean`, `Cont.lean`, `Exist.lean`)
- **Separation.** If two shapes are closer than a multiple of `1/q`, the centres of their groups agree after a rotation or
  reflection of the lattice of directions. There are at most `32 m` of these for words of length `m`.
  (`Shape.lean`, `Separation.lean`, `Main.lean`)
- **Persistence.** A further fixed point argument, with one additional variable for each new normal, shows that the solutions
  persist for all nearby even measures with finite support. General measures follow by approximation and by the weak continuity
  of the chord measure. (`Persist.lean`, `Family.lean`, `Discrete.lean`, `General.lean`, `WeakCont.lean`, `Concrete.lean`, `OpenMain.lean`)
- **Smoothness.** A positive density excludes edges and corners; the radius of curvature is then given by the potential on the
  boundary, and each derivative of the boundary gives one more derivative of the potential.
  (`Density.lean`, `Strict.lean`, `Sector.lean`, `Derivative.lean`, `Boundary.lean`, `Smooth.lean`, `Final.lean`)

`docs/statement-map.md` lists the steps with the corresponding theorems.

## What is not formalized or not claimed

- No numerical value of `q₀`, `c₁`, `c₂` or `C` is given.
- The number of solutions is only bounded from below. The equal-mass polygons are not shown to be isolated.
- The bodies in `exists_smooth_separated_solutions` are shown to be `C^∞`, not real-analytic.
- The recovery statements assume that the events or errors in question are measurable.
- The relation between chord measures and the first variation of chord integrals is not formalized. The measures are defined by
  their integral formula.
- Nothing is proved in dimension three or higher.

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `PlanarPacking/`: the development, using only Mathlib.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.
- `docs/statement-map.md`: the steps of the proof and the corresponding theorems.
- `scripts/`: checks of the sources and of the statements.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is not used.
To check the Lean proofs, run `lake exe cache get` and `lake build`. On Linux with `bwrap`, `bash scripts/verify-comparator.sh`
compares `Solution.lean` with `Challenge.lean` and rechecks the proofs with the kernels of the Lean distribution.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and a first informal proof were generated with the AI system GPT-6.3 Astra at the request of the author.
Claude Opus 5.6 (Anthropic) reworked the argument, wrote the Lean statements and proofs, and prepared this repository. In
particular the proof of persistence and the choice of the density differ from the informal proof. No human expert has reviewed
the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
