module
public import Mathlib

/-!
# Chord measures of planar convex bodies
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit vector of angle `θ`. -/
noncomputable def dir (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The Riesz potential `∫_K |x - y| ^ (q - 3) dy`. -/
noncomputable def potential (q : ℝ) (K : Set Plane) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y in K, ENNReal.ofReal (‖x - y‖ ^ (q - 3))

/-- `u` is an outer unit normal of `K` at `x`. -/
def IsOuterNormal (K : Set Plane) (x u : Plane) : Prop :=
  ‖u‖ = 1 ∧ ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫

open scoped Classical in
/-- The outer unit normal at the points where it is unique, and `0` elsewhere. -/
noncomputable def gaussMap (K : Set Plane) (x : Plane) : Plane :=
  if h : ∃! u, IsOuterNormal K x u then h.choose else 0

/-- The unnormalised `L_p` chord measure with chord exponent `q`: the image under the Gauss map
of the measure `2 ⟨x, ν(x)⟩ ^ (1 - p) (∫_K |x - y| ^ (q - 3) dy) dH¹(x)` on the boundary. -/
noncomputable def chordMeasure (p q : ℝ) (K : Set Plane) : Measure Plane :=
  Measure.map (gaussMap K) ((μH[1].restrict (frontier K)).withDensity fun x =>
    ENNReal.ofReal (⟪x, gaussMap K x⟫ ^ (1 - p)) * (2 * potential q K x))

/-- The radius of the smallest disc centred at the origin which contains `K`. -/
noncomputable def outerRadius (K : Set Plane) : ℝ := sSup (norm '' K)

/-- The radius of the largest disc centred at the origin which is contained in `K`. -/
noncomputable def innerRadius (K : Set Plane) : ℝ := sSup {r | Metric.closedBall 0 r ⊆ K}

/-- The distance of the shapes of two sets: both are rescaled to outer radius one, and the
Hausdorff distance is minimised over all rotations and reflections of the second one. -/
noncomputable def shapeDist (K L : Set Plane) : ℝ :=
  ⨅ U : Plane ≃ₗᵢ[ℝ] Plane,
    Metric.hausdorffDist ((outerRadius K)⁻¹ • K) (U '' ((outerRadius L)⁻¹ • L))

/-- The measure with mass `M` at each of the `2 N` equally spaced directions. -/
noncomputable def equalMass (N : ℕ) (M : ℝ) : Measure Plane :=
  ∑ j : Fin (2 * N), ENNReal.ofReal M • dirac (dir (((j : ℕ) : ℝ) * π / N))

instance (N : ℕ) (M : ℝ) : IsFiniteMeasure (equalMass N M) := by
  unfold equalMass
  have : ∀ j : Fin (2 * N), IsFiniteMeasure
      (ENNReal.ofReal M • dirac (dir (((j : ℕ) : ℝ) * π / N)) : Measure Plane) := fun j =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

/-- The measure is carried by the unit circle and is invariant under the antipodal map. -/
structure IsEvenOnCircle (μ : Measure Plane) : Prop where
  carried : μ (Metric.sphere (0 : Plane) 1)ᶜ = 0
  even : μ.map Neg.neg = μ

/-- The bodies `K i` are origin-symmetric solutions of the equation `chordMeasure p q K = μ`, they
are `C / q`-round, and the mutual distances of their shapes lie between `c / q` and `C / q`. -/
structure SeparatedSolutions (p q c C : ℝ) (μ : Measure Plane) {L : ℕ}
    (K : Fin L → ConvexBody Plane) : Prop where
  symm : ∀ i, ∀ x ∈ K i, -x ∈ K i
  interior_nonempty : ∀ i, (interior (K i : Set Plane)).Nonempty
  solves : ∀ i, chordMeasure p q (K i) = μ
  round : ∀ i, 1 - C / q ≤ innerRadius (K i : Set Plane) / outerRadius (K i : Set Plane)
  separated : ∀ i j, i ≠ j → c / q ≤ shapeDist (K i) (K j)
  close : ∀ i j, shapeDist (K i) (K j) ≤ C / q

/-- The measure on the unit circle with density `g` with respect to the angle. -/
noncomputable def circleMeasure (g : ℝ → ℝ) : Measure Plane :=
  Measure.map dir ((volume.restrict (Ioc 0 (2 * π))).withDensity fun θ => ENNReal.ofReal (g θ))

/-- The length of the chord of `K` issuing from `z` in the direction `dir θ`. -/
noncomputable def radialLength (K : Set Plane) (z : Plane) (θ : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ z + t • dir θ ∈ K}

/-- The dual quermassintegral `(1 / 2) ∫ ρ(z, θ) ^ (q - 1) dθ` with respect to `z`. -/
noncomputable def dualVolume (q : ℝ) (K : Set Plane) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (radialLength K z θ ^ (q - 1))

/-- The planar `L_p` chord measure in the usual normalisation, with the factor `2 q / π`. -/
noncomputable def lpChordMeasure (p q : ℝ) (K : Set Plane) : Measure Plane :=
  Measure.map (gaussMap K) ((μH[1].restrict (frontier K)).withDensity fun x =>
    ENNReal.ofReal (⟪x, gaussMap K x⟫ ^ (1 - p)) *
      (ENNReal.ofReal (2 * q / π) * dualVolume q K x))

section
open scoped ContDiff

/-- The boundary of `K` is parametrised by the outer unit normal `dir θ`, the parametrisation is
of class `C ^ ∞`, and its speed, the radius of curvature, is positive and finite everywhere. -/
def SmoothPositivelyCurved (K : Set Plane) : Prop :=
  ∃ x : ℝ → Plane, ContDiff ℝ ∞ x ∧ range x = frontier K ∧
    (∀ θ, IsOuterNormal K (x θ) (dir θ)) ∧
    ∃ ρ : ℝ → ℝ, ∀ θ, 0 < ρ θ ∧ HasDerivAt x (ρ θ • dir (θ + π / 2)) θ

end

end PlanarPacking
