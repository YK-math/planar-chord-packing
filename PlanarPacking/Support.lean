module
public import PlanarPacking.WeakCont

/-!
# Support values, bodies whose chord measure has finite support, symmetry
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

/-- The support function. -/
noncomputable def supp (K : Set Plane) (u : Plane) : ℝ := sSup ((fun y => ⟪y, u⟫) '' K)

namespace Between
variable {r R : ℝ} {K : Set Plane} (B : Between r R K)
include B

theorem bddAbove_supp (u : Plane) : BddAbove ((fun y => ⟪y, u⟫) '' K) :=
  (B.isCompact.image (by fun_prop)).bddAbove

theorem le_supp {y : Plane} (hy : y ∈ K) (u : Plane) : ⟪y, u⟫ ≤ supp K u :=
  le_csSup (B.bddAbove_supp u) ⟨y, hy, rfl⟩

theorem supp_le {u : Plane} {a : ℝ} (h : ∀ y ∈ K, ⟪y, u⟫ ≤ a) : supp K u ≤ a :=
  csSup_le ⟨_, 0, B.zero_mem, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem exists_supp (u : Plane) : ∃ y ∈ K, ⟪y, u⟫ = supp K u := by
  obtain ⟨y, hy, h⟩ := B.isCompact.exists_isMaxOn ⟨0, B.zero_mem⟩
    (f := fun y => ⟪y, u⟫) (by fun_prop)
  exact ⟨y, hy, le_antisymm (B.le_supp hy u) (B.supp_le fun z hz => h hz)⟩

theorem supp_eq {x u : Plane} (hx : x ∈ K) (h : IsOuterNormal K x u) : supp K u = ⟪x, u⟫ :=
  le_antisymm (B.supp_le h.2) (B.le_supp hx u)

theorem r_le_supp {u : Plane} (hu : ‖u‖ = 1) : r ≤ supp K u := by
  have h1 : r • u ∈ K := B.lower (by
    rw [mem_closedBall_zero_iff, norm_smul, hu, Real.norm_of_nonneg B.pos.le, mul_one])
  have h2 := B.le_supp h1 u
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h2

theorem supp_le_R {u : Plane} (hu : ‖u‖ = 1) : supp K u ≤ R := by
  refine B.supp_le fun y hy => ?_
  have := real_inner_le_norm y u
  rw [hu, mul_one] at this
  exact this.trans (B.norm_le hy)

theorem supp_smul_le {r' R' : ℝ} {K' : Set Plane} (B' : Between r' R' K') {t : ℝ} (ht : 0 ≤ t)
    (h : t • K ⊆ K') (u : Plane) : t * supp K u ≤ supp K' u := by
  obtain ⟨y, hy, hyu⟩ := B.exists_supp u
  rw [← hyu, ← real_inner_smul_left]
  exact B'.le_supp (h (smul_mem_smul_set hy)) u

theorem pot_pos {q : ℝ} (hq : 3 ≤ q) {x : Plane} (hx : x ∈ K) : 0 < pot q K x := by
  rw [pot, integral_pos_iff_support_of_nonneg (fun y => by positivity) (B.integrableOn_kernel hq hx)]
  rw [Measure.restrict_apply₀' B.closed.measurableSet.nullMeasurableSet]
  have h1 : ball (0 : Plane) r \ {x} ⊆ (Function.support fun y => ‖x - y‖ ^ (q - 3)) ∩ K := by
    rintro y ⟨hy, hyx⟩
    refine ⟨?_, B.lower (ball_subset_closedBall hy)⟩
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hyx h.symm)
    exact (Real.rpow_pos_of_pos this _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [measure_diff_null (measure_singleton x)]
  exact measure_ball_pos _ _ B.pos

theorem dens_pos (p : ℝ) {q : ℝ} (hq : 3 ≤ q) {y : Plane} (hy : rad K y ∈ frontier K \ corners K) :
    0 < dens p q K y := by
  have h1 := B.pos.trans_le (B.r_le_inner (B.nrm_spec hy))
  have h2 := B.pot_pos hq (B.frontier_subset hy.1)
  unfold dens
  positivity

/-- The normals at almost all rays belong to every set of full chord measure. -/
theorem ae_nrm_mem (p : ℝ) {q : ℝ} (hq : 3 ≤ q) {U : Set Plane} (hU : MeasurableSet U)
    (h : chordMeasure p q K Uᶜ = 0) : ∀ᵐ y ∂(volume.restrict K), nrm K (rad K y) ∈ U := by
  have hm : Measurable fun y => nrm K (rad K y) := B.measurable_nrm.comp B.measurable_rad
  have h1 := B.lintegral_chordMeasure p hq (φ := Uᶜ.indicator 1) (measurable_one.indicator hU.compl)
  have hm2 : Measurable fun y => Uᶜ.indicator (1 : Plane → ℝ≥0∞) (nrm K (rad K y)) *
      ENNReal.ofReal (dens p q K y) :=
    ((measurable_one.indicator hU.compl).comp hm).mul (B.measurable_dens p hq).ennreal_ofReal
  rw [lintegral_indicator_one hU.compl, h, eq_comm, lintegral_eq_zero_iff hm2] at h1
  filter_upwards [h1, ae_restrict_of_ae B.ae_smooth] with y hy hs
  by_contra hyU
  have h2 : ENNReal.ofReal (dens p q K y) = 0 := by
    simpa [indicator_of_mem (show nrm K (rad K y) ∈ Uᶜ from hyU)] using hy
  rw [ENNReal.ofReal_eq_zero] at h2
  exact absurd (B.dens_pos p hq hs.2) (not_lt.2 h2)

/-- A body is the intersection of the supporting half-planes with normals in a set of full chord
measure. -/
theorem mem_of_supp (p : ℝ) {q : ℝ} (hq : 3 ≤ q) {U : Set Plane} (hU : MeasurableSet U)
    (h : chordMeasure p q K Uᶜ = 0) {z : Plane} (hz : ∀ u ∈ U, ⟪z, u⟫ ≤ supp K u) : z ∈ K := by
  by_contra hzK
  have hr := B.pos
  set g := gauge K z with hg
  have hg1 : 1 < g := not_le.1 fun h => hzK (B.gauge_le_one_iff.1 h)
  have hc := B.continuous_gauge
  set O : Set Plane := {y | gauge K y < 1 ∧ ‖z - (2 * g) • y‖ < (gauge K y * (2 * g) - 1) * r} with hO
  have hOo : IsOpen O := by
    have h1 : IsOpen {y : Plane | gauge K y < 1} := isOpen_lt hc continuous_const
    have h2 : IsOpen {y : Plane | ‖z - (2 * g) • y‖ < (gauge K y * (2 * g) - 1) * r} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact h1.inter h2
  have hOn : (2 * g)⁻¹ • z ∈ O := by
    have h1 : gauge K ((2 * g)⁻¹ • z) = 1 / 2 := by
      rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul, ← hg]; field_simp
    have h2 : (2 * g) • (2 * g)⁻¹ • z = z := by
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    refine ⟨by rw [h1]; norm_num, ?_⟩
    rw [h1, h2, sub_self, norm_zero]
    have : 0 < (g - 1) * r := mul_pos (by linarith) hr
    linarith
  have hOK : O ⊆ K := fun y hy => B.gauge_le_one_iff.1 hy.1.le
  have h1 : ∀ᵐ y : Plane, y ∈ O → nrm K (rad K y) ∈ U := by
    have := (ae_restrict_iff' B.closed.measurableSet).1 (B.ae_nrm_mem p hq hU h)
    exact this.mono fun y hy hyO => hy (hOK hyO)
  obtain ⟨y, hyO, hy1, hy2⟩ : ∃ y ∈ O, nrm K (rad K y) ∈ U ∧
      (y ≠ 0 ∧ rad K y ∈ frontier K \ corners K) := by
    by_contra hcon
    push Not at hcon
    have h2 : (volume : Measure Plane) O = 0 := by
      refine measure_mono_null ?_ (h1.and B.ae_smooth)
      intro y hy h
      exact hcon y hy (h.1 hy) h.2.1 h.2.2
    exact (hOo.measure_pos volume ⟨_, hOn⟩).ne' h2
  set ν := nrm K (rad K y) with hν
  have hN := B.nrm_spec hy2.2
  have hs := B.supp_eq (B.frontier_subset hy2.2.1) hN
  have hsr := B.r_le_inner hN
  rw [← hν] at hs hsr
  have hgy := B.gauge_pos hy2.1
  have hy3 : y = gauge K y • rad K y := by
    rw [rad, smul_smul, mul_inv_cancel₀ hgy.ne', one_smul]
  have h3 : ⟪y, ν⟫ = gauge K y * supp K ν := by
    conv_lhs => rw [hy3]
    rw [real_inner_smul_left, hs]
  have h4 := (abs_le.1 (abs_real_inner_le_norm (z - (2 * g) • y) ν)).1
  rw [show ‖ν‖ = 1 from hN.1, mul_one, inner_sub_left, real_inner_smul_left, h3] at h4
  have h5 := hz ν hy1
  have h6 := hyO.2
  rw [hs] at h4 h5
  have h7 : 0 < gauge K y * (2 * g) - 1 := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonpos_of_nonneg hcon hr.le
    linarith [norm_nonneg (z - (2 * g) • y)]
  have h8 := mul_le_mul_of_nonneg_left hsr h7.le
  linarith

section symm
variable (hs : ∀ y ∈ K, -y ∈ K)
include hs

omit B in
theorem neg_mem_iff {y : Plane} : -y ∈ K ↔ y ∈ K := ⟨fun h => by simpa using hs _ h, hs y⟩

omit B in
theorem gauge_neg' (y : Plane) : gauge K (-y) = gauge K y := gauge_neg (fun x hx => hs x hx) y

omit B in
theorem rad_neg (y : Plane) : rad K (-y) = -rad K y := by
  rw [rad, gauge_neg' hs, smul_neg]; rfl

omit B in
theorem normal_neg {x u : Plane} (h : IsOuterNormal K x u) : IsOuterNormal K (-x) (-u) := by
  refine ⟨by rw [norm_neg]; exact h.1, fun y hy => ?_⟩
  have := h.2 _ (hs y hy)
  rwa [inner_neg_neg, inner_neg_right, ← inner_neg_left]

theorem supp_neg (u : Plane) : supp K (-u) = supp K u := by
  have key : ∀ v, supp K (-v) ≤ supp K v := fun v => B.supp_le fun y hy => by
    rw [inner_neg_right, ← inner_neg_left]; exact B.le_supp (hs y hy) v
  refine le_antisymm (key u) ?_
  have := key (-u); rwa [neg_neg] at this

theorem smooth_neg {x : Plane} (hx : x ∈ frontier K \ corners K) :
    -x ∈ frontier K \ corners K ∧ nrm K (-x) = -nrm K x := by
  have h0 : -x ∈ frontier K := by
    rw [← B.gauge_eq_one_iff, gauge_neg' hs, B.gauge_eq_one_iff]; exact hx.1
  have hu : ∃! u, IsOuterNormal K x u := by by_contra h; exact hx.2 ⟨hx.1, h⟩
  have h1 : ∃! u, IsOuterNormal K (-x) u := by
    refine ⟨-nrm K x, normal_neg hs (B.nrm_spec hx), fun u hu' => ?_⟩
    have := normal_neg hs hu'
    rw [neg_neg] at this
    rw [← hu.unique this (B.nrm_spec hx), neg_neg]
  have h2 : -x ∈ frontier K \ corners K := ⟨h0, fun h => h.2 h1⟩
  exact ⟨h2, h1.unique (B.nrm_spec h2) (normal_neg hs (B.nrm_spec hx))⟩

omit B in
theorem pot_neg (q : ℝ) (x : Plane) (hK : MeasurableSet K) : pot q K (-x) = pot q K x := by
  rw [pot, pot, ← integral_indicator hK, ← integral_indicator hK,
    ← integral_neg_eq_self (μ := (volume : Measure Plane))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ K
  · simp only [indicator_of_mem hy, indicator_of_mem (hs y hy)]
    rw [← neg_add', norm_neg, sub_eq_add_neg]
    congr 2
  · simp only [indicator_of_notMem hy, indicator_of_notMem fun h => hy ((neg_mem_iff hs).1 h)]

/-- The chord measure of a symmetric body is even. -/
theorem chordMeasure_neg (p : ℝ) {q : ℝ} (hq : 3 ≤ q) :
    (chordMeasure p q K).map Neg.neg = chordMeasure p q K := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφn : Measurable fun u => φ (-u) := hφ.comp measurable_neg
  rw [lintegral_map hφ measurable_neg, B.lintegral_chordMeasure p hq hφn,
    B.lintegral_chordMeasure p hq hφ, ← lintegral_indicator B.closed.measurableSet,
    ← lintegral_indicator B.closed.measurableSet,
    ← lintegral_neg_eq_self (μ := (volume : Measure Plane))]
  refine lintegral_congr_ae ?_
  filter_upwards [B.ae_smooth] with y hy
  obtain ⟨h1, h2⟩ := B.smooth_neg hs hy.2
  by_cases hyK : y ∈ K
  · rw [indicator_of_mem (hs y hyK), indicator_of_mem hyK]
    simp only [dens, Function.comp, rad_neg hs, h2, neg_neg, inner_neg_neg,
      pot_neg hs q _ B.closed.measurableSet]
  · rw [indicator_of_notMem hyK, indicator_of_notMem fun h => hyK ((neg_mem_iff hs).1 h)]

end symm
end Between

section
variable {r R : ℝ} {K : ℕ → Set Plane} {K₀ : Set Plane} (B : ∀ n, Between r R (K n))
  (B₀ : Between r R K₀) (hK : Conv K K₀)
include B B₀ hK

theorem supp_tendsto (u : Plane) : Tendsto (fun n => supp (K n) u) atTop (𝓝 (supp K₀ u)) := by
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have h1 : ∀ a : ℝ, Tendsto (fun t : ℝ => t * a) (𝓝[<] 1) (𝓝 a) := fun a => by
    have h2 : Continuous fun t : ℝ => t * a := by fun_prop
    have := (h2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [one_mul] at this
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨t, h2, ht⟩ := (((h1 (supp K₀ u)).eventually (lt_mem_nhds ha)).and hI).exists
    filter_upwards [hK t ht] with n hn
    exact h2.trans_le (B₀.supp_smul_le (B n) ht.1.le hn.1 u)
  · obtain ⟨t, h2, ht⟩ := (((h1 a).eventually (lt_mem_nhds ha)).and hI).exists
    filter_upwards [hK t ht] with n hn
    exact lt_of_mul_lt_mul_left (((B n).supp_smul_le B₀ ht.1.le hn.2 u).trans_lt h2) ht.1.le

end

end PlanarPacking
