module
public import PlanarPacking.Polygon
public import PlanarPacking.Cover
public import PlanarPacking.LocalInt

/-!
# Cartesian coordinates, frames and the rescaling of an edge integral
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

/-- The point with given Cartesian coordinates. -/
noncomputable def toPl (y : ℝ × ℝ) : Plane := !₂[y.1, y.2]

theorem measurePreserving_toPl : MeasurePreserving toPl := by
  have := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  convert this using 1
  funext y; ext i; fin_cases i <;> rfl

theorem measurableEmbedding_toPl : MeasurableEmbedding toPl := by
  have := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  convert this using 1
  funext y; ext i; fin_cases i <;> rfl

theorem inner_toPl (y : ℝ × ℝ) (θ : ℝ) : ⟪toPl y, dir θ⟫ = y.1 * cos θ + y.2 * sin θ := by
  simp [toPl, dir, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [dir, Fin.sum_univ_two]

theorem norm_toPl_sub (x y : ℝ × ℝ) : ‖toPl x - toPl y‖ =
    √((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [toPl, Fin.sum_univ_two]

theorem measurePreserving_rot (θ : ℝ) : MeasurePreserving (rot θ) := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have h2 := (rotation (Circle.exp θ)).measurePreserving
  have h3 := (h1.comp h2).comp h1.symm
  convert h3 using 1
  funext y
  simp only [Function.comp, rot]
  ext
  · simp [Complex.measurableEquivRealProd, Complex.exp_re, Complex.exp_im, Circle.coe_exp]
    ring
  · simp [Complex.measurableEquivRealProd, Complex.exp_re, Complex.exp_im, Circle.coe_exp]
    ring

theorem rot_neg_rot (θ : ℝ) (y : ℝ × ℝ) : rot θ (rot (-θ) y) = y := by
  have h := sin_sq_add_cos_sq θ
  ext
  · simp only [rot, cos_neg, sin_neg]; linear_combination y.1 * h
  · simp only [rot, cos_neg, sin_neg]; linear_combination y.2 * h

theorem measurable_rot (θ : ℝ) : Measurable (rot θ) := by unfold rot; fun_prop

theorem measurableEmbedding_rot (θ : ℝ) : MeasurableEmbedding (rot θ) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := rot (-θ)) (measurable_rot θ) ?_
    (measurable_rot _) fun y => by simpa using rot_neg_rot (-θ) y
  have : range (rot θ) = univ := range_eq_univ.2 fun y => ⟨_, rot_neg_rot θ y⟩
  rw [this]; exact MeasurableSet.univ

/-- Integration over a plane set in a rotated and reflected frame. -/
theorem lintegral_frame (θ : ℝ) (P : Set Plane) (F : Plane → ℝ≥0∞) :
    ∫⁻ y in P, F y = ∫⁻ y in (fun y => toPl (rot θ (-y))) ⁻¹' P, F (toPl (rot θ (-y))) := by
  have h : MeasurePreserving (fun y : ℝ × ℝ => toPl (rot θ (-y))) :=
    (measurePreserving_toPl.comp (measurePreserving_rot θ)).comp (measurePreserving_neg volume)
  have h2 : MeasurableEmbedding (fun y : ℝ × ℝ => toPl (rot θ (-y))) :=
    (measurableEmbedding_toPl.comp (measurableEmbedding_rot θ)).comp
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
  exact (h.setLIntegral_comp_preimage_emb h2 F P).symm

/-- Integration over an edge, parametrised by arc length. -/
theorem lintegral_edge (θ R τ κ : ℝ) {P : Set Plane} (hP : MeasurableSet P) (F : Plane → ℝ≥0∞) :
    ∫⁻ y in {y | y ∈ P ∧ ⟪y, dir (θ + κ)⟫ = R * cos κ - τ}, F y ∂μH[1] =
      ∫⁻ w in (fun w => toPl (rot θ (edgePt R τ κ w))) ⁻¹' P,
        F (toPl (rot θ (edgePt R τ κ w))) := by
  set γ : ℝ → Plane := fun w => toPl (rot θ (edgePt R τ κ w)) with hγ
  have hs := sin_sq_add_cos_sq θ
  have hk := sin_sq_add_cos_sq κ
  have h1 : Isometry γ := by
    refine Isometry.of_dist_eq fun v w => ?_
    rw [dist_eq_norm, hγ, norm_toPl_sub, Real.dist_eq, ← sqrt_sq_eq_abs]
    congr 1
    simp only [rot, edgePt]
    linear_combination (v - w) ^ 2 * (sin κ ^ 2 + cos κ ^ 2) * hs + (v - w) ^ 2 * hk
  have h2 : {y | y ∈ P ∧ ⟪y, dir (θ + κ)⟫ = R * cos κ - τ} = P ∩ range γ := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, and_congr_right_iff]
    intro _
    constructor
    · intro hy
      have e : y = toPl (y 0, y 1) := by ext i; fin_cases i <;> simp [toPl]
      rw [e, inner_toPl, cos_add, sin_add] at hy
      refine ⟨R * sin κ - y 0 * sin (θ + κ) + y 1 * cos (θ + κ), ?_⟩
      conv_rhs => rw [e]
      rw [hγ]
      simp only
      congr 1
      rw [cos_add, sin_add]
      simp only at hy
      ext
      · simp only [rot, edgePt]
        linear_combination (-cos θ * cos κ + sin θ * sin κ) * hy +
          (y 0 * sin κ ^ 2 + y 0 * cos κ ^ 2) * hs + (-R * cos θ + y 0) * hk
      · simp only [rot, edgePt]
        linear_combination (-sin θ * cos κ - cos θ * sin κ) * hy +
          (y 1 * sin κ ^ 2 + y 1 * cos κ ^ 2) * hs + (-R * sin θ + y 1) * hk
    · rintro ⟨w, rfl⟩
      rw [hγ]
      simp only
      rw [inner_toPl, cos_add, sin_add]
      simp only [rot, edgePt]
      linear_combination (R * cos κ - τ * cos κ ^ 2 - τ * sin κ ^ 2) * hs - τ * hk
  have h3 : MeasurePreserving γ volume (μH[1].restrict (range γ)) := by
    refine ⟨h1.continuous.measurable, ?_⟩
    rw [← hausdorffMeasure_real]
    exact h1.map_hausdorffMeasure (Or.inl zero_le_one)
  rw [h2, ← Measure.restrict_restrict hP]
  exact (h3.setLIntegral_comp_preimage_emb h1.isClosedEmbedding.measurableEmbedding F P).symm

/-- Rescaling of a one-dimensional integral. -/
theorem lintegral_scale {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ w, F w = ENNReal.ofReal c⁻¹ * ∫⁻ ω, F (ω / c) := by
  have h := Real.smul_map_volume_mul_left (a := c⁻¹) (by positivity)
  have hemb : MeasurableEmbedding (fun x : ℝ => c⁻¹ * x) :=
    (MeasurableEquiv.mulLeft₀ c⁻¹ (by positivity)).measurableEmbedding
  conv_lhs => rw [← h]
  rw [lintegral_smul_measure, hemb.lintegral_map, abs_of_pos (by positivity), smul_eq_mul]
  congr 2
  funext ω
  rw [div_eq_inv_mul]

theorem lintegral_locPt {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (R : ℝ) {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y, F y = ENNReal.ofReal (β * Δ)⁻¹ * (ENNReal.ofReal β⁻¹ *
      ∫⁻ p : ℝ × ℝ, F (locPt β Δ R p.1 p.2)) := by
  have hloc : Measurable fun p : ℝ × ℝ => F (locPt β Δ R p.1 p.2) :=
    hF.comp (by unfold locPt; fun_prop)
  rw [volume_eq_prod, lintegral_prod_symm _ hF.aemeasurable, lintegral_prod _ hloc.aemeasurable,
    lintegral_scale (mul_pos hβ hΔ)]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext v
  rw [← lintegral_sub_left_eq_self _ R, lintegral_scale hβ]
  rfl

theorem integrable_integrand {B a β Δ b s t R τ κ : ℝ} {K : Set (ℝ × ℝ)}
    (hK : MeasurableSet K) (h : ∀ p, integrand β Δ R τ κ K p ≤ major B p) :
    Integrable (integrand β Δ R τ κ K) := by
  refine (integrable_major B).mono' (measurable_integrand _ _ _ _ _ hK).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (integrand_nonneg _ _ _ _ _ _ _)]
  exact h p

/-- The iterated integral over an edge and the body, in rescaled variables. -/
theorem lintegral_edge_body {B β Δ R τ κ : ℝ} {K : Set (ℝ × ℝ)} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hK : MeasurableSet K) (h : ∀ p, integrand β Δ R τ κ K p ≤ major B p) :
    ∫⁻ w in edgePt R τ κ ⁻¹' K, ∫⁻ y in K, ENNReal.ofReal (ker β (edgePt R τ κ w) y) =
      ENNReal.ofReal ((β ^ 3 * Δ ^ 2)⁻¹ * ∫ p, integrand β Δ R τ κ K p) := by
  have hc : 0 < β * Δ := mul_pos hβ hΔ
  have he : Measurable (edgePt R τ κ) := by unfold edgePt; fun_prop
  have hker : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (ker β (edgePt R τ κ p.1) p.2) := by
    unfold ker edgePt; fun_prop
  have e1 : ∀ w, (edgePt R τ κ ⁻¹' K).indicator (fun w => ∫⁻ y in K,
      ENNReal.ofReal (ker β (edgePt R τ κ w) y)) w = ENNReal.ofReal (β * Δ)⁻¹ *
        (ENNReal.ofReal β⁻¹ * ∫⁻ p : ℝ × ℝ, (edgePt R τ κ ⁻¹' K).indicator (fun w =>
          K.indicator (fun y => ENNReal.ofReal (ker β (edgePt R τ κ w) y))
            (locPt β Δ R p.1 p.2)) w) := by
    intro w
    by_cases hw : w ∈ edgePt R τ κ ⁻¹' K
    · simp only [indicator_of_mem hw]
      rw [← lintegral_indicator hK, lintegral_locPt hβ hΔ R]
      exact (hker.comp (by fun_prop : Measurable fun y : ℝ × ℝ => (w, y))).indicator hK
    · simp only [indicator_of_notMem hw]; simp
  rw [← lintegral_indicator (he hK)]
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_scale hc]
  have e2 : ∀ ω, ∀ p : ℝ × ℝ, (edgePt R τ κ ⁻¹' K).indicator (fun w =>
      K.indicator (fun y => ENNReal.ofReal (ker β (edgePt R τ κ w) y))
        (locPt β Δ R p.1 p.2)) (ω / (β * Δ)) = ENNReal.ofReal (integrand β Δ R τ κ K (ω, p)) := by
    rintro ω ⟨v, u⟩
    by_cases h1 : edgePt R τ κ (ω / (β * Δ)) ∈ K
    · by_cases h2 : locPt β Δ R v u ∈ K
      · rw [integrand_of_mem h1 h2, indicator_of_mem (by exact h1), indicator_of_mem h2]
      · rw [integrand_of_not fun hh => h2 hh.2, indicator_of_mem (by exact h1),
          indicator_of_notMem h2, ENNReal.ofReal_zero]
    · rw [integrand_of_not fun hh => h1 hh.1, indicator_of_notMem (by exact h1),
        ENNReal.ofReal_zero]
  simp_rw [e2]
  have hm := measurable_integrand β Δ R τ κ hK
  rw [← lintegral_prod (μ := volume) (ν := volume)
    (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (integrand β Δ R τ κ K p)) hm.ennreal_ofReal.aemeasurable,
    ← volume_eq_prod, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_integrand (B := B) (a := 0) (b := 0) (s := 0) (t := 0) hK h)
      (Eventually.of_forall fun p => integrand_nonneg _ _ _ _ _ _ _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem rpow_sqrt_ker {β : ℝ} (x y : ℝ × ℝ) :
    √((x.1 + y.1) ^ 2 + (x.2 + y.2) ^ 2) ^ β = 2 ^ β * ker β x y := by
  rw [ker, Real.sqrt_eq_rpow, ← rpow_mul (by positivity)]
  have e : (x.1 + y.1) ^ 2 + (x.2 + y.2) ^ 2 =
      2 ^ (2 : ℝ) * (((x.1 + y.1) / 2) ^ 2 + ((x.2 + y.2) / 2) ^ 2) := by
    rw [rpow_two]; ring
  rw [e, mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num)]
  congr 2 <;> ring

end PlanarPacking
