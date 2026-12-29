module
public import PlanarPacking.Defs

/-!
# The chord measure of a polygon
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- The intersection of the half-planes `⟪y, u i⟫ ≤ h i`. -/
def poly {ι : Type*} (u : ι → Plane) (h : ι → ℝ) : Set Plane := {y | ∀ i, ⟪y, u i⟫ ≤ h i}

/-- The edge number `i`. -/
def edge {ι : Type*} (u : ι → Plane) (h : ι → ℝ) (i : ι) : Set Plane :=
  {y | y ∈ poly u h ∧ ⟪y, u i⟫ = h i}

section
variable {ι : Type*} [Finite ι] {u : ι → Plane} {h : ι → ℝ}

omit [Finite ι] in
theorem isClosed_poly : IsClosed (poly u h) := by
  rw [poly, Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

omit [Finite ι] in
theorem isClosed_edge (i : ι) : IsClosed (edge u h i) :=
  isClosed_poly.inter (isClosed_eq (by fun_prop) continuous_const)

theorem frontier_poly (hu : ∀ i, ‖u i‖ = 1) : frontier (poly u h) = ⋃ i, edge u h i := by
  ext y
  rw [isClosed_poly.frontier_eq, Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hcon
    push Not at hcon
    refine h2 (mem_interior_iff_mem_nhds.2 ?_)
    have : ∀ i, ∀ᶠ z in 𝓝 y, ⟪z, u i⟫ < h i := fun i =>
      (show Continuous fun z : Plane => ⟪z, u i⟫ by fun_prop).continuousAt.eventually_lt
        continuousAt_const (lt_of_le_of_ne (h1 i) fun h => hcon i ⟨h1, h⟩)
    filter_upwards [eventually_all.2 this] with z hz i using (hz i).le
  · rintro ⟨i, h1, h2⟩
    refine ⟨h1, fun hcon => ?_⟩
    have h3 : Tendsto (fun ε : ℝ => y + ε • u i) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun ε : ℝ => y + ε • u i := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h4, h5⟩ := ((h3.eventually (mem_interior_iff_mem_nhds.1 hcon)).and
      self_mem_nhdsWithin).exists
    have h6 := h4 i
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu i, h2] at h6
    have : (0 : ℝ) < ε := h5
    simp at h6
    linarith

theorem normal_unique (hu : ∀ i, ‖u i‖ = 1) {i : ι} {y : Plane} (hy : y ∈ edge u h i)
    (hs : ∀ j, j ≠ i → ⟪y, u j⟫ < h j) : gaussMap (poly u h) y = u i := by
  have key : ∀ v, IsOuterNormal (poly u h) y v ↔ v = u i := by
    intro v
    constructor
    · rintro ⟨hv, hmax⟩
      have small : ∀ d : Plane, ⟪d, u i⟫ ≤ 0 → ⟪d, v⟫ ≤ 0 := by
        intro d hd
        have h3 : Tendsto (fun ε : ℝ => y + ε • d) (𝓝[>] 0) (𝓝 y) := by
          have : Continuous fun ε : ℝ => y + ε • d := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        have h4 : ∀ j, ∀ᶠ z in 𝓝 y, j ≠ i → ⟪z, u j⟫ < h j := fun j => by
          by_cases hj : j = i
          · simp [hj]
          · filter_upwards [(show Continuous fun z : Plane => ⟪z, u j⟫ by
              fun_prop).continuousAt.eventually_lt continuousAt_const (hs j hj)] with z hz _
              using hz
        obtain ⟨ε, h5, h6⟩ := ((h3.eventually (eventually_all.2 h4)).and
          self_mem_nhdsWithin).exists
        have hε : (0 : ℝ) < ε := h6
        have h7 := hmax (y + ε • d) fun j => by
          by_cases hj : j = i
          · subst hj
            rw [inner_add_left, inner_smul_left, hy.2]
            have := mul_nonpos_of_nonneg_of_nonpos hε.le hd
            simpa using this
          · exact (h5 j hj).le
        rw [inner_add_left, inner_smul_left] at h7
        simp only [conj_trivial, add_le_iff_nonpos_right] at h7
        by_contra hcon
        push Not at hcon
        linarith [mul_pos hε hcon]
      have a1 := small (v - ⟪v, u i⟫ • u i) (by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu i]; simp)
      have a2 := small (-u i) (by
        rw [inner_neg_left, real_inner_self_eq_norm_sq, hu i]; norm_num)
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv,
        real_inner_comm v (u i)] at a1
      rw [inner_neg_left, real_inner_comm] at a2
      simp only [conj_trivial] at a1
      have a3 : ⟪v, u i⟫ ≤ 1 := by
        simpa [hv, hu i] using real_inner_le_norm v (u i)
      have a4 : ⟪v, u i⟫ = 1 := by nlinarith
      exact (inner_eq_one_iff_of_norm_eq_one hv (hu i)).1 a4
    · rintro rfl
      exact ⟨hu i, fun z hz => by rw [hy.2]; exact hz i⟩
  have hex : ∃! v, IsOuterNormal (poly u h) y v := ⟨u i, (key _).2 rfl, fun v hv => (key v).1 hv⟩
  rw [gaussMap, dif_pos hex]
  exact (key _).1 hex.choose_spec.1

omit [Finite ι] in
theorem inter_edge_subsingleton (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hpos : ∀ i, 0 < h i) {i j : ι} (hij : i ≠ j) :
    (edge u h i ∩ edge u h j).Subsingleton := by
  rintro y ⟨hy1, hy2⟩ z ⟨hz1, hz2⟩
  have e1 : (y - z) 0 * u i 0 + (y - z) 1 * u i 1 = 0 := by
    have : ⟪y - z, u i⟫ = 0 := by rw [inner_sub_left, hy1.2, hz1.2, sub_self]
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using this
  have e2 : (y - z) 0 * u j 0 + (y - z) 1 * u j 1 = 0 := by
    have : ⟪y - z, u j⟫ = 0 := by rw [inner_sub_left, hy2.2, hz2.2, sub_self]
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using this
  have f1 : u i 0 ^ 2 + u i 1 ^ 2 = 1 := by
    have := hu i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [Fin.sum_univ_two] using this
  have f2 : u j 0 ^ 2 + u j 1 ^ 2 = 1 := by
    have := hu j
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [Fin.sum_univ_two] using this
  set D := u i 0 * u j 1 - u i 1 * u j 0 with hD
  have hD0 : D ≠ 0 := by
    intro h0
    -- parallel normals are equal or opposite
    have g : (u i 0 * u j 0 + u i 1 * u j 1) ^ 2 = 1 := by
      have : (u i 0 * u j 0 + u i 1 * u j 1) ^ 2 + D ^ 2 =
        (u i 0 ^ 2 + u i 1 ^ 2) * (u j 0 ^ 2 + u j 1 ^ 2) := by rw [hD]; ring
      rw [h0, f1, f2] at this
      linarith
    have g2 : ⟪u i, u j⟫ = u i 0 * u j 0 + u i 1 * u j 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rcases eq_or_eq_neg_of_sq_eq_sq _ (1 : ℝ) (g.trans (one_pow 2).symm) with g | g
    · rw [← g2] at g
      exact hij (hinj ((inner_eq_one_iff_of_norm_eq_one (hu i) (hu j)).1 g))
    · have g3 : u j = -u i := by
        have : ⟪u i, -u j⟫ = 1 := by rw [inner_neg_right, g2, g, neg_neg]
        have := (inner_eq_one_iff_of_norm_eq_one (hu i) (by rw [norm_neg, hu j])).1 this
        rw [this, neg_neg]
      have := hy2.2
      rw [g3, inner_neg_right, hy1.2] at this
      linarith [hpos i, hpos j]
  have k0 : (y - z) 0 = 0 := by
    have : (y - z) 0 * D = 0 := by rw [hD]; linear_combination u j 1 * e1 - u i 1 * e2
    exact (mul_eq_zero.1 this).resolve_right hD0
  have k1 : (y - z) 1 = 0 := by
    have : (y - z) 1 * D = 0 := by rw [hD]; linear_combination u i 0 * e2 - u j 0 * e1
    exact (mul_eq_zero.1 this).resolve_right hD0
  refine sub_eq_zero.1 ?_
  ext i
  fin_cases i
  · exact k0
  · exact k1

theorem gaussMap_ae (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (hpos : ∀ i, 0 < h i)
    (i : ι) : ∀ᵐ y ∂(μH[1].restrict (edge u h i) : Measure Plane),
      gaussMap (poly u h) y = u i ∧ ⟪y, u i⟫ = h i := by
  have := noAtoms_hausdorff Plane (d := 1) one_pos
  have h1 : ∀ j, j ≠ i → μH[1] (edge u h i ∩ edge u h j) = 0 := fun j hj =>
    (inter_edge_subsingleton hu hinj hpos hj.symm).measure_zero _
  have h2 : ∀ᵐ y ∂(μH[1] : Measure Plane), ∀ j, j ≠ i → y ∉ edge u h i ∩ edge u h j := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h1 j hj)] with y hy _ using hy
  rw [ae_restrict_iff' (isClosed_edge i).measurableSet]
  filter_upwards [h2] with y hy hyi
  refine ⟨normal_unique hu hyi fun j hj => lt_of_le_of_ne (hyi.1 j) fun hh =>
    hy j hj ⟨hyi, hyi.1, hh⟩, hyi.2⟩

/-- The chord measure of a polygon. -/
theorem chordMeasure_poly {ι : Type*} [Fintype ι] {u : ι → Plane} {h : ι → ℝ} (p q : ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (hpos : ∀ i, 0 < h i) :
    chordMeasure p q (poly u h) = ∑ i, (∫⁻ y in edge u h i,
      ENNReal.ofReal (h i ^ (1 - p)) * (2 * potential q (poly u h) y) ∂μH[1]) • dirac (u i) := by
  have := noAtoms_hausdorff Plane (d := 1) one_pos
  have hd : Pairwise (Function.onFun (AEDisjoint (μH[1] : Measure Plane)) (edge u h)) :=
    fun i j hij => (inter_edge_subsingleton hu hinj hpos hij).measure_zero _
  have hm : ∀ i, NullMeasurableSet (edge u h i) (μH[1] : Measure Plane) := fun i =>
    (isClosed_edge i).measurableSet.nullMeasurableSet
  have hg : ∀ i, gaussMap (poly u h) =ᵐ[μH[1].restrict (edge u h i)] fun _ => u i := fun i =>
    (gaussMap_ae hu hinj hpos i).mono fun y hy => hy.1
  rw [chordMeasure, frontier_poly hu, restrict_iUnion_ae hd hm, withDensity_sum]
  set f : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (⟪x, gaussMap (poly u h) x⟫ ^ (1 - p)) *
    (2 * potential q (poly u h) x) with hf
  have hae : ∀ i, gaussMap (poly u h) =ᵐ[(μH[1].restrict (edge u h i)).withDensity f]
      fun _ => u i := fun i => (withDensity_absolutelyContinuous _ _).ae_eq (hg i)
  have hgm : AEMeasurable (gaussMap (poly u h))
      (sum fun i => (μH[1].restrict (edge u h i)).withDensity f) :=
    aemeasurable_sum_measure_iff.2 fun i => aemeasurable_const.congr (hae i).symm
  ext s hs
  rw [map_apply_of_aemeasurable hgm hs]
  rw [Measure.finsetSum_apply]
  have hns := hgm.nullMeasurable hs
  rw [Measure.sum_apply₀ _ hns, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_apply_of_aemeasurable (aemeasurable_const.congr (hae i).symm) hs,
    Measure.map_congr (hae i), Measure.map_const, withDensity_apply _ MeasurableSet.univ,
    restrict_univ]
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [gaussMap_ae hu hinj hpos i] with y hy
  rw [hf]; simp only [hy.1, hy.2]

end
end PlanarPacking
