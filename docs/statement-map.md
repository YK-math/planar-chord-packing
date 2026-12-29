# Statement map

Notation: `β = q - 3`, `Δ = π / (8 m)` is the angle between neighbouring normals, `m` is the length of a binary word, and a body
has `16 m` normals. All rows marked "proved" have no hypotheses beyond those in the Lean statement.

| Mathematical step | Lean | Status |
|---|---|---|
| Chord measure, distance of shapes, separated family, smooth boundary with positive curvature | `chordMeasure`, `shapeDist`, `SeparatedSolutions`, `SmoothPositivelyCurved` (`Defs.lean`) | definition |
| Words, groups `(2,3,3)` and `(3,2,3)`, their centres; two groups of two normals are never neighbours | `ctr`, `centres`, `next_group` | proved |
| Two words with centres that agree up to the dihedral group are congruent; at most `32 m` words are congruent to a given one | `congruent_of_near`, `card_congruent_le`, `exists_incongruent_words` | proved |
| The polygon of a word, its edges, and the determination of a point by the three constraints of its group | `bodyPl`, `LocalHyp`, `Scale.mem_frame_iff` | proved |
| Upper bound for the kernel with constants independent of `m` | `energy_bound`, `major` | proved |
| The mass of an edge as an integral over scaled variables | `edge_mass` | proved |
| Limit of the masses, uniform in the word, the group and the parameters | `limitMass`, `uniform_mass` | proved |
| Zero of the limiting system and its invertible derivative | `root_value`, `hasFDerivAt_limitMass` | proved |
| A box on which the corrected map is stable under small perturbations | `exists_box` | proved |
| Brouwer's fixed point theorem for boxes | `brouwer_box` | proved |
| A polygon with equal masses for each word | `exists_equal_masses` | proved |
| Radii, vertices near radius one, polar angles of points of large radius | `Scale.ball_subset`, `Scale.apex_mem`, `Scale.near_centre` | proved |
| Shapes at distance less than `1/β` have congruent words | `separated` | proved |
| Choice of `m` for each large `q`; number of words | `exists_blocks`, `exp_count` | proved |
| At least `exp(c √q)` separated polygons with one equal-mass measure | `exists_separated_family` | proved |
| Null set of points with several normals; `⟨x, ν⟩ dH¹` is twice the area under the radial projection | `bdry_eq_radial` | proved |
| Weak continuity of the chord measure under Hausdorff convergence, `q > 3` | `tendsto_integral_chordMeasure` | proved |
| Persistence of a solution for nearby even measures with finite support | `Family.discrete` | proved |
| Approximation of even measures by even measures with finite support | `exists_discrete_approx` | proved |
| Persistence for all even measures in a weakly open set | `Family.persist`, `exists_open_separated` | proved |
| A positive analytic trigonometric density in the open set | `trigDensity_analytic`, `trigDensity_tendsto` | proved |
| A continuous positive density gives one boundary point for each normal and one normal for each boundary point | `CircleSolution` (`Strict.lean`, `Sector.lean`) | proved |
| The radius of curvature exists and is given by the density, the support function and the potential | `CircleSolution.hasDerivAt_pt`, `curvRadius` | proved |
| The potential on the boundary as an integral over normals, and its derivative | `CircleSolution.pot_pt`, `CircleSolution.hasDerivAt_pot` | proved |
| Smoothness by induction | `CircleSolution.contDiff_pt_of_density`, `smooth_of_chordMeasure_eq` | proved |
| `h'' + h` is the radius of curvature | `CircleSolution.supp_ode` | proved, not compared |
| Relation to the usual normalisation | `lpChordMeasure_eq` | proved |
| Bounds for the recovery from data that depend on the chord measure only | `SeparatedSolutions.recovery`, `SeparatedSolutions.expected_error` | proved |
| The disc has error at most `C / q` for all solutions of the family | `SeparatedSolutions.disc_error` | proved, not compared |
| Exact number of solutions; isolated solutions; explicit constants | none | not claimed |
| Chord measures as first variations of chord integrals | none | not formalized |
| Dimensions three and higher | none | not claimed |
