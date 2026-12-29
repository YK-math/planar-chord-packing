module
public import PlanarPacking.Smooth
public import PlanarPacking.Density
public import PlanarPacking.OpenMain
public import PlanarPacking.Recovery

/-!
# Many smooth solutions for one positive real-analytic density
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

theorem circleMeasure_isEven {g : ℝ → ℝ} (hg : Measurable g) (hper : ∀ θ, g (θ + π) = g θ) :
    IsEvenOnCircle (circleMeasure g) := by
  refine ⟨?_, circleMeasure_even hg hper⟩
  rw [circleMeasure, map_apply continuous_dir.measurable Metric.isClosed_sphere.measurableSet.compl]
  have : dir ⁻¹' (Metric.sphere (0 : Plane) 1)ᶜ = ∅ := by
    ext θ; simp [norm_dir]
  rw [this, measure_empty]

/-- Solutions for a smooth positive density are smooth with positive curvature. -/
theorem CircleSolution.smooth {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane}
    (S : CircleSolution p q g r R K) (hg : ContDiff ℝ ∞ g) : SmoothPositivelyCurved K := by
  refine ⟨pt K, ?_, ?_, fun θ => (S.pt_spec θ).2, curvRadius p q g K,
    fun θ => ⟨S.curvRadius_pos θ, S.hasDerivAt_pt θ⟩⟩
  · rw [contDiff_infty]
    intro n
    exact (S.contDiff_pt_of_density (hg.of_le (by exact_mod_cast le_top))).of_le
      (by exact_mod_cast n.le_succ)
  · ext x; constructor
    · rintro ⟨θ, rfl⟩; exact S.pt_mem_frontier θ
    · intro hx
      obtain ⟨u, hu⟩ := S.between.exists_normal hx
      obtain ⟨θ, -, rfl⟩ := exists_dir_eq hu.1
      exact ⟨θ, (S.eq_pt (S.between.frontier_subset hx) hu).symm⟩

/-- For every symmetric body with nonempty interior whose chord measure has a smooth positive
density, the boundary is smooth with positive curvature. -/
theorem smooth_of_chordMeasure_eq {p q : ℝ} (hq : 3 < q) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ θ, 0 < g θ) (hper : Function.Periodic g (2 * π)) {K : ConvexBody Plane}
    (hs : ∀ x ∈ K, -x ∈ K) (hi : (interior (K : Set Plane)).Nonempty)
    (hK : chordMeasure p q (K : Set Plane) = circleMeasure g) :
    SmoothPositivelyCurved (K : Set Plane) := by
  obtain ⟨r, R, B⟩ := exists_between hs hi
  exact CircleSolution.smooth (p := p) (q := q) ⟨B, hq, hK, hg.continuous, hpos, hper⟩ hg

/-- **Main theorem.** For every real `p` there are positive constants such that for all large real
`q` some even positive real-analytic density on the circle is the chord measure of at least
`exp (c₁ √q)` origin-symmetric bodies with smooth positively curved boundary. The bodies are
`C / q`-round and the mutual distances of their shapes lie between `c₂ / q` and `C / q`. -/
theorem exists_smooth_separated_solutions (p : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ C > 0, ∃ q₀ > (3 : ℝ), ∀ q ≥ q₀,
      ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g univ ∧ (∀ θ, 0 < g θ) ∧ (∀ θ, g (θ + π) = g θ) ∧
        ∃ (L : ℕ) (K : Fin L → ConvexBody Plane), exp (c₁ * √q) ≤ L ∧
          SeparatedSolutions p q c₂ C (circleMeasure g) K ∧
          ∀ i, SmoothPositivelyCurved (K i : Set Plane) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, C, hC, q₀, hq₀, H⟩ := exists_open_separated p
  refine ⟨c₁, hc₁, c₂, hc₂, C, hC, q₀, hq₀, fun q hq => ?_⟩
  obtain ⟨N, M, L, 𝒰, hN, -, hM, hL, hU, hmem, hsol⟩ := H q hq
  obtain ⟨n, hn⟩ := ((trigDensity_tendsto hN hM).eventually (hU.mem_nhds hmem)).exists
  set g := trigDensity N M n with hg
  have hper : ∀ θ, g (θ + π) = g θ := trigDensity_add_pi N M n
  have hcont : Continuous g := continuous_trigDensity N M n
  have han : AnalyticOnNhd ℝ g univ := trigDensity_analytic N M n
  obtain ⟨K, hK⟩ := hsol _ hn (circleMeasure_isEven hcont.measurable hper)
  refine ⟨g, han, trigDensity_pos hN hM n, hper, L, K, hL, hK, fun i => ?_⟩
  refine smooth_of_chordMeasure_eq (by linarith) (contDiffOn_univ.1 (han.contDiffOn uniqueDiffOn_univ))
    (trigDensity_pos hN hM n) (fun θ => ?_) (hK.symm i) (hK.interior_nonempty i) (hK.solves i)
  exact (congrArg g (by ring : θ + 2 * π = θ + π + π)).trans ((hper _).trans (hper _))

end PlanarPacking
