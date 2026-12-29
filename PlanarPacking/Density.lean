module
public import PlanarPacking.Open
public import PlanarPacking.Strict

/-!
# Positive trigonometric densities close to equal point masses
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff BoundedContinuousFunction

theorem lintegral_circleMeasure {g : ℝ → ℝ} (hg : Measurable g) {φ : Plane → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ u, φ u ∂(circleMeasure g) =
      ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (g θ) * φ (dir θ) := by
  rw [circleMeasure, lintegral_map hφ continuous_dir.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal
    (hφ.comp continuous_dir.measurable)

theorem isFiniteMeasure_circleMeasure {g : ℝ → ℝ} (hg : Continuous g) :
    IsFiniteMeasure (circleMeasure g) := by
  have h : IntegrableOn g (Ioc 0 (2 * π)) :=
    (hg.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self
  have := isFiniteMeasure_withDensity_ofReal h.2
  unfold circleMeasure
  infer_instance

theorem integral_circleMeasure {g : ℝ → ℝ} (hg : Continuous g) (hp : ∀ θ, 0 ≤ g θ)
    {φ : Plane → ℝ} (hφ : Continuous φ) : ∫ u, φ u ∂(circleMeasure g) =
      ∫ θ in (0 : ℝ)..2 * π, g θ * φ (dir θ) := by
  rw [circleMeasure, integral_map continuous_dir.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le two_pi_pos.le]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [ENNReal.toReal_ofReal (hp θ), smul_eq_mul]

theorem circleMeasure_even {g : ℝ → ℝ} (hg : Measurable g) (hper : ∀ θ, g (θ + π) = g θ) :
    (circleMeasure g).map Neg.neg = circleMeasure g := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ measurable_neg, lintegral_circleMeasure (φ := fun u => φ (-u)) hg (hφ.comp measurable_neg),
    lintegral_circleMeasure hg hφ]
  set F : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal (g θ) * φ (dir θ) with hF
  have hFp : Function.Periodic F (2 * π) := fun θ => by
    have h1 : dir (θ + 2 * π) = dir θ := dir_periodic θ
    have h2 : g (θ + 2 * π) = g θ := by
      rw [show θ + 2 * π = θ + π + π by ring, hper, hper]
    simp only [hF, h1, h2]
  have e1 : ∀ θ, ENNReal.ofReal (g θ) * φ (-dir θ) = F (θ + π) := fun θ => by
    simp only [hF, dir_add_pi, hper]
  simp only [e1]
  have e2 := (measurePreserving_add_right volume π).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight π) F (Ioc π (π + 2 * π))
  have e3 : (fun x : ℝ => x + π) ⁻¹' Ioc π (π + 2 * π) = Ioc 0 (2 * π) := by
    ext x; simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e3] at e2
  rw [e2]
  have e := (isAddFundamentalDomain_Ioc two_pi_pos 0).setLIntegral_eq
    (isAddFundamentalDomain_Ioc two_pi_pos π) F hFp.map_vadd_zmultiples
  rw [zero_add] at e
  exact e.symm

/-- The basic cosBump with its maximum at `0`. -/
noncomputable def cosBump (x : ℝ) : ℝ := (1 + cos x) / 2

theorem cosBump_nonneg (x : ℝ) : 0 ≤ cosBump x := by unfold cosBump; linarith [neg_one_le_cos x]

theorem cosBump_zero : cosBump 0 = 1 := by simp [cosBump]

theorem continuous_cosBump : Continuous cosBump := by unfold cosBump; fun_prop

theorem cosBump_periodic : Function.Periodic cosBump (2 * π) := fun x => by simp [cosBump]

/-- The mass of the powers of the cosBump. -/
noncomputable def bumpMass (n : ℕ) : ℝ := ∫ x in Icc (-π) π, cosBump x ^ n

theorem bumpMass_pos (n : ℕ) : 0 < bumpMass n := by
  rw [bumpMass, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  refine intervalIntegral.integral_pos (by linarith [pi_pos])
    (continuous_cosBump.pow n).continuousOn (fun x _ => pow_nonneg (cosBump_nonneg x) n)
    ⟨0, ⟨by linarith [pi_pos], pi_pos.le⟩, by rw [cosBump_zero, one_pow]; exact one_pos⟩

theorem cosBump_tendsto {F : ℝ → ℝ} (hF : Continuous F) (hper : Function.Periodic F (2 * π)) (φ : ℝ) :
    Tendsto (fun n : ℕ => (bumpMass n)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cosBump (θ - φ) ^ n * F θ) atTop
      (𝓝 (F φ)) := by
  have hpi := pi_pos
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := (volume : Measure ℝ)) (s := Icc (-π) π) (x₀ := 0) (c := cosBump) (g := fun x => F (φ + x))
    isCompact_Icc continuous_cosBump.continuousOn (fun y hy hy0 => by
      rw [cosBump_zero, cosBump]
      have h1 : cos y ≠ 1 := fun h => by
        rw [cos_eq_one_iff_of_lt_of_lt (by linarith [hy.1]) (by linarith [hy.2])] at h
        exact hy0 h
      linarith [lt_of_le_of_ne (cos_le_one y) h1])
    (fun x _ => cosBump_nonneg x) (by rw [cosBump_zero]; exact one_pos)
    (by rw [interior_Icc, closure_Ioo (by linarith)]; constructor <;> linarith)
    (by fun_prop)
  simp only [add_zero, smul_eq_mul] at h
  refine h.congr fun n => ?_
  rw [bumpMass]; congr 1
  have hp : Function.Periodic (fun θ => cosBump (θ - φ) ^ n * F θ) (2 * π) := fun θ => by
    have h1 : cosBump (θ + 2 * π - φ) = cosBump (θ - φ) := by
      rw [show θ + 2 * π - φ = θ - φ + 2 * π by ring]; exact cosBump_periodic _
    simp only [h1, hper θ]
  have a1 := hp.intervalIntegral_add_eq 0 (φ + -π)
  rw [zero_add, show φ + -π + 2 * π = φ + π by ring,
    ← intervalIntegral.integral_comp_add_left] at a1
  rw [a1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  refine intervalIntegral.integral_congr fun b _ => ?_
  simp only [add_sub_cancel_left]

/-- A positive trigonometric polynomial with bumps at the `2 N` equally spaced directions. -/
noncomputable def trigDensity (N : ℕ) (M : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, M * ((bumpMass n)⁻¹ * cosBump (θ - j * π / N) ^ n +
    (bumpMass n)⁻¹ * cosBump (θ - (j * π / N + π)) ^ n)

theorem trigDensity_analytic (N : ℕ) (M : ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (trigDensity N M n) univ := by
  have hb : ∀ φ : ℝ, AnalyticOnNhd ℝ (fun θ => cosBump (θ - φ)) univ := fun φ θ _ => by
    unfold cosBump
    exact (analyticAt_const.add (analyticAt_cos.comp_of_eq (by fun_prop) rfl)).div_const
  unfold trigDensity
  exact fun θ _ => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
    ((analyticAt_const.mul ((hb _ θ trivial).pow n)).add
      (analyticAt_const.mul ((hb _ θ trivial).pow n)))

theorem continuous_trigDensity (N : ℕ) (M : ℝ) (n : ℕ) : Continuous (trigDensity N M n) := by
  have := continuous_cosBump
  unfold trigDensity; fun_prop

theorem cosBump_sub_pi (x : ℝ) : cosBump (x - π) = (1 - cos x) / 2 := by
  rw [cosBump, cos_sub_pi]; ring

theorem trigDensity_pos {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M) (n : ℕ) (θ : ℝ) :
    0 < trigDensity N M n θ := by
  refine Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.2 hN⟩
  have h0 := inv_pos.2 (bumpMass_pos n)
  rw [← mul_add]
  refine mul_pos hM (mul_pos h0 ?_)
  rw [← sub_sub, cosBump_sub_pi]
  set c := cos (θ - j * π / N) with hc
  have h1 : cosBump (θ - j * π / N) = (1 + c) / 2 := rfl
  have h2 : -1 ≤ c := neg_one_le_cos _
  have h3 : c ≤ 1 := cos_le_one _
  rw [h1]
  rcases le_or_gt 0 c with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos (by linarith) n) (pow_nonneg (by linarith) n)
  · exact add_pos_of_nonneg_of_pos (pow_nonneg (by linarith) n) (pow_pos (by linarith) n)

theorem trigDensity_add_pi (N : ℕ) (M : ℝ) (n : ℕ) (θ : ℝ) :
    trigDensity N M n (θ + π) = trigDensity N M n θ := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : θ + π - (j * π / N + π) = θ - j * π / N := by ring
  have h2 : cosBump (θ + π - j * π / N) = cosBump (θ - (j * π / N + π)) := by
    rw [show θ + π - j * π / N = θ - (j * π / N + π) + 2 * π by ring]; exact cosBump_periodic _
  rw [h1, h2]; ring

theorem integral_equalMass {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 ≤ M) (f : Plane →ᵇ ℝ) :
    ∫ u, f u ∂(equalMass N M) = ∑ j ∈ Finset.range N,
      M * (f (dir (j * π / N)) + f (dir (j * π / N + π))) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [equalMass, integral_finsetSum_measure fun j _ => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact f.integrable _]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hM, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => M * f (dir ((j : ℝ) * π / N))) (2 * N), two_mul,
    Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ((N + j : ℕ) : ℝ) * π / N = j * π / N + π := by push_cast; field_simp; ring
  rw [h]; ring

theorem trigDensity_tendsto {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M) :
    Tendsto (β := FiniteMeasure Plane) (fun n => ⟨circleMeasure (trigDensity N M n),
        isFiniteMeasure_circleMeasure (continuous_trigDensity N M n)⟩) atTop
      (𝓝 (⟨equalMass N M, inferInstance⟩ : FiniteMeasure Plane)) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  change Tendsto (fun n => ∫ x, f x ∂(circleMeasure (trigDensity N M n))) atTop
    (𝓝 (∫ x, f x ∂(equalMass N M)))
  rw [integral_equalMass hN hM.le f]
  have hF : Continuous fun θ => f (dir θ) := f.continuous.comp continuous_dir
  have hFp : Function.Periodic (fun θ => f (dir θ)) (2 * π) := fun θ => by
    simp only; rw [dir_periodic θ]
  have h : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range N,
      M * ((bumpMass n)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, cosBump (θ - j * π / N) ^ n * f (dir θ)) +
        (bumpMass n)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cosBump (θ - (j * π / N + π)) ^ n * f (dir θ))) atTop
      (𝓝 (∑ j ∈ Finset.range N, M * (f (dir (j * π / N)) + f (dir (j * π / N + π))))) :=
    tendsto_finsetSum _ fun j _ =>
      ((cosBump_tendsto hF hFp _).add (cosBump_tendsto hF hFp _)).const_mul M
  refine h.congr fun n => ?_
  rw [integral_circleMeasure (continuous_trigDensity N M n)
    (fun θ => (trigDensity_pos hN hM n θ).le) f.continuous]
  have hi : ∀ φ : ℝ, IntervalIntegrable (fun θ => cosBump (θ - φ) ^ n * f (dir θ)) volume 0 (2 * π) :=
    fun φ => (((continuous_cosBump.comp (by fun_prop)).pow n).mul hF).intervalIntegrable _ _
  have e : ∀ θ, trigDensity N M n θ * f (dir θ) = ∑ j ∈ Finset.range N,
      M * ((bumpMass n)⁻¹ * (cosBump (θ - j * π / N) ^ n * f (dir θ)) +
        (bumpMass n)⁻¹ * (cosBump (θ - (j * π / N + π)) ^ n * f (dir θ))) := fun θ => by
    rw [trigDensity, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (((hi _).const_mul _).add ((hi _).const_mul _)).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end PlanarPacking
