module
public import PlanarPacking.Boundary

/-!
# Solutions for a smooth positive density are smooth
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

theorem hasDerivAt_dir (t : ℝ) : HasDerivAt dir (dir (t + π / 2)) t := by
  have h := ((hasDerivAt_cos t).smul_const (dir 0)).add
    ((hasDerivAt_sin t).smul_const (dir (0 + π / 2)))
  have e : ∀ s, dir s = cos s • dir 0 + sin s • dir (0 + π / 2) := fun s => by
    rw [← dir_add_eq, zero_add]
  rw [funext e]
  refine h.congr_deriv ?_
  simp only [cos_add_pi_div_two, sin_add_pi_div_two]

theorem contDiff_dir {n : ℕ∞ω} : ContDiff ℝ n dir := by
  have e : dir = fun s => cos s • dir 0 + sin s • dir (0 + π / 2) := funext fun s => by
    rw [← dir_add_eq, zero_add]
  rw [e]
  exact (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

theorem hasDerivAt_kernel {β : ℝ} (hβ : 0 < β) {w : ℝ → Plane} {w' : Plane} {a : ℝ}
    (hw : HasDerivAt w w' a) (e : Plane) :
    HasDerivAt (fun s => ⟪w s, e⟫ * ‖w s‖ ^ β)
      (⟪w', e⟫ * ‖w a‖ ^ β + ⟪w a, e⟫ * (β * ‖w a‖ ^ (β - 2) * ⟪w a, w'⟫)) a := by
  have hi : HasDerivAt (fun s => ⟪w s, e⟫) ⟪w', e⟫ a := by
    refine (hw.inner ℝ (hasDerivAt_const a e)).congr_deriv ?_
    rw [inner_zero_right, zero_add]
  by_cases h0 : w a = 0
  · rw [hasDerivAt_iff_tendsto_slope] at hi ⊢
    have hc : Tendsto (fun s => ‖w s‖ ^ β) (𝓝[≠] a) (𝓝 (‖w a‖ ^ β)) :=
      ((hw.continuousAt.norm.rpow_const (Or.inr hβ.le)).tendsto).mono_left nhdsWithin_le_nhds
    have h := hi.mul hc
    rw [h0, inner_zero_left, zero_mul, add_zero]
    rw [h0] at h
    refine h.congr fun s => ?_
    simp only [slope_def_field, h0, inner_zero_left, zero_mul, sub_zero]
    ring
  · have hn : 0 < ‖w a‖ := norm_pos_iff.2 h0
    have h2 : HasDerivAt (fun s => (‖w s‖ ^ 2) ^ (β / 2))
        (2 * ⟪w a, w'⟫ * (β / 2) * (‖w a‖ ^ 2) ^ (β / 2 - 1)) a :=
      hw.norm_sq.rpow_const (Or.inl (by positivity))
    have e1 : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, (x ^ 2) ^ y = x ^ (2 * y) := fun x hx y => by
      rw [← rpow_natCast, ← rpow_mul hx]; norm_num
    have e2 : (fun s => (‖w s‖ ^ 2) ^ (β / 2)) = fun s => ‖w s‖ ^ β := funext fun s => by
      rw [e1 _ (norm_nonneg _)]; congr 1; ring
    rw [e2, e1 _ (norm_nonneg _), show 2 * (β / 2 - 1) = β - 2 by ring] at h2
    refine (hi.mul h2).congr_deriv ?_
    ring

/-- The kernel of the derivative of the potential along the boundary. -/
noncomputable def dkernel (β : ℝ) (w e e' : Plane) : ℝ :=
  ⟪e', e⟫ * ‖w‖ ^ β + β * (⟪w, e⟫ * ⟪w, e'⟫ * ‖w‖ ^ (β - 2))

theorem dkernel_smul {β : ℝ} (hβ : 0 < β) (b : ℝ) (D e e' : Plane) :
    dkernel β (b • D) e e' = |b| ^ β * dkernel β D e e' := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [dkernel, zero_rpow hβ.ne']
  · have hb' : 0 < |b| := abs_pos.2 hb
    have e1 : |b| ^ β = b ^ 2 * |b| ^ (β - 2) := by
      rw [← sq_abs, ← rpow_natCast |b| 2, ← rpow_add hb']; congr 1; norm_num
    simp only [dkernel, norm_smul, norm_eq_abs, real_inner_smul_left,
      mul_rpow (abs_nonneg b) (norm_nonneg D)]
    rw [e1]; ring

theorem dkernel_bound {β : ℝ} (hβ : 0 < β) (w : Plane) {e e' : Plane} (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) : |dkernel β w e e'| ≤ (1 + β) * ‖w‖ ^ β := by
  have h1 : |⟪e', e⟫| ≤ 1 := by simpa [he, he'] using abs_real_inner_le_norm e' e
  have h2 : |⟪w, e⟫| ≤ ‖w‖ := by simpa [he] using abs_real_inner_le_norm w e
  have h3 : |⟪w, e'⟫| ≤ ‖w‖ := by simpa [he'] using abs_real_inner_le_norm w e'
  have h4 : ‖w‖ * ‖w‖ * ‖w‖ ^ (β - 2) ≤ ‖w‖ ^ β := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [zero_rpow hβ.ne']
    · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [← pow_two, ← rpow_natCast ‖w‖ 2, ← rpow_add hn]
      refine le_of_eq (congrArg _ ?_); norm_num
  have h5 := rpow_nonneg (norm_nonneg w) β
  have h6 := rpow_nonneg (norm_nonneg w) (β - 2)
  have h7 : |⟪w, e⟫ * ⟪w, e'⟫ * ‖w‖ ^ (β - 2)| ≤ ‖w‖ ^ β := by
    rw [abs_mul, abs_mul, abs_of_nonneg h6]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)) h6).trans h4
  calc |dkernel β w e e'| ≤ |⟪e', e⟫ * ‖w‖ ^ β| + |β * (⟪w, e⟫ * ⟪w, e'⟫ * ‖w‖ ^ (β - 2))| :=
        abs_add_le _ _
    _ ≤ 1 * ‖w‖ ^ β + β * ‖w‖ ^ β := by
        rw [abs_mul, abs_mul β, abs_of_nonneg h5, abs_of_pos hβ]
        exact add_le_add (mul_le_mul_of_nonneg_right h1 h5) (mul_le_mul_of_nonneg_left h7 hβ.le)
    _ = _ := by ring

theorem contDiff_chordQuot {ρ : ℝ → ℝ} {n : ℕ} (hρ : ContDiff ℝ n ρ) :
    ContDiff ℝ n fun x : ℝ × ℝ => chordQuot ρ x.1 x.2 := by
  have h : ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) fun y : (ℝ × ℝ) × ℝ =>
      ρ (y.1.1 + y.2 * y.1.2) • dir (y.1.1 + y.2 * y.1.2 + π / 2) := by
    have h1 : ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) fun y : (ℝ × ℝ) × ℝ => y.1.1 + y.2 * y.1.2 := by fun_prop
    exact ((show ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) ρ from hρ).comp h1).smul
      (contDiff_dir.comp (h1.add contDiff_const))
  exact h.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

/-- The weight `|b| ^ β` as a measure. -/
noncomputable def powMeasure (β : ℝ) : Measure ℝ :=
  volume.withDensity fun b => ((|b| ^ β).toNNReal : ℝ≥0∞)

theorem powMeasure_locallyFinite {β : ℝ} (hβ : 0 < β) : IsLocallyFiniteMeasure (powMeasure β) :=
  IsLocallyFiniteMeasure.withDensity_coe
    (continuous_real_toNNReal.comp (continuous_abs.rpow_const fun _ => Or.inr hβ.le))

theorem integral_powMeasure {β : ℝ} (hβ : 0 < β) {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x ∂(powMeasure β) = ∫ x in a..b, |x| ^ β * f x := by
  have hm : Measurable fun b : ℝ => (|b| ^ β).toNNReal :=
    (continuous_real_toNNReal.comp (continuous_abs.rpow_const fun _ => Or.inr hβ.le)).measurable
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, powMeasure,
    restrict_withDensity measurableSet_Ioc, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, coe_toNNReal _ (rpow_nonneg (abs_nonneg x) β)]

/-- The regular part of the kernel after the substitution `t = θ + b`. -/
noncomputable def regKernel (β : ℝ) (ρ : ℝ → ℝ) (θ b : ℝ) : ℝ :=
  ρ (θ + b) * dkernel β (chordQuot ρ θ b) (dir (θ + b)) (dir (θ + π / 2))

theorem contDiffOn_regKernel (β : ℝ) {ρ : ℝ → ℝ} {n : ℕ} (hρ : ContDiff ℝ n ρ)
    (hp : ∀ t, 0 < ρ t) :
    ContDiffOn ℝ n (regKernel β ρ).uncurry (univ ×ˢ uIcc (-π) π) := by
  have hD : ContDiffOn ℝ n (fun x : ℝ × ℝ => chordQuot ρ x.1 x.2) (univ ×ˢ uIcc (-π) π) :=
    (contDiff_chordQuot hρ).contDiffOn
  have h0 : ∀ x ∈ (univ ×ˢ uIcc (-π) π : Set (ℝ × ℝ)), chordQuot ρ x.1 x.2 ≠ 0 := fun x hx =>
    chordQuot_ne_zero hρ.continuous hp _ (by
      have := hx.2
      rw [uIcc_of_le (by linarith [pi_pos])] at this
      exact abs_le.2 this)
  have hN : ∀ γ : ℝ, ContDiffOn ℝ n (fun x : ℝ × ℝ => ‖chordQuot ρ x.1 x.2‖ ^ γ)
      (univ ×ˢ uIcc (-π) π) := fun γ =>
    (hD.norm ℝ h0).rpow_const_of_ne fun x hx => (norm_pos_iff.2 (h0 x hx)).ne'
  have h1 : ContDiff ℝ n fun x : ℝ × ℝ => dir (x.1 + x.2) := contDiff_dir.comp (by fun_prop)
  have h2 : ContDiff ℝ n fun x : ℝ × ℝ => dir (x.1 + π / 2) := contDiff_dir.comp (by fun_prop)
  have h3 : ContDiff ℝ n fun x : ℝ × ℝ => ρ (x.1 + x.2) := hρ.comp (by fun_prop)
  exact h3.contDiffOn.mul (((h2.inner ℝ h1).contDiffOn.mul (hN β)).add
    (contDiffOn_const.mul (((hD.inner ℝ h1.contDiffOn).mul (hD.inner ℝ h2.contDiffOn)).mul (hN _))))

theorem contDiff_regIntegral {β : ℝ} (hβ : 0 < β) {ρ : ℝ → ℝ} {n : ℕ} (hρ : ContDiff ℝ n ρ)
    (hp : ∀ t, 0 < ρ t) :
    ContDiff ℝ n fun θ => ∫ b in (-π)..π, |b| ^ β * regKernel β ρ θ b := by
  have := powMeasure_locallyFinite hβ
  have h := ContDiffOn.parametric_intervalIntegral (μ := powMeasure β) (n := (n : ℕ∞))
    (f := regKernel β ρ) isOpen_univ (contDiffOn_regKernel β hρ hp)
  rw [contDiffOn_univ] at h
  have e : (fun θ => ∫ b in (-π)..π, |b| ^ β * regKernel β ρ θ b) =
      fun θ => ∫ b in (-π)..π, regKernel β ρ θ b ∂(powMeasure β) := funext fun θ =>
    (integral_powMeasure hβ (by linarith [pi_pos]) _).symm
  rw [e]; exact h

namespace CircleSolution
variable {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane} (S : CircleSolution p q g r R K)
include S

theorem supp_dir_periodic : Function.Periodic (fun t => supp K (dir t)) (2 * π) := fun t => by
  simp only; rw [dir_periodic t]

theorem curvRadius_periodic : Function.Periodic (curvRadius p q g K) (2 * π) := fun t => by
  rw [curvRadius, curvRadius, wt, wt, dir_periodic t, S.pt_periodic t, S.per t]

theorem curvRadius_bound : ∃ M, ∀ t, curvRadius p q g K t ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    S.continuous_curvRadius.continuousOn
  refine ⟨M, fun t => ?_⟩
  obtain ⟨s, hs, h⟩ := S.curvRadius_periodic.exists_mem_Ico₀ two_pi_pos t
  rw [h]; exact hM (mem_image_of_mem _ (Ico_subset_Icc_self hs))

theorem norm_pt_sub_le (s t : ℝ) : ‖pt K s - pt K t‖ ≤ 2 * R :=
  S.between.isCompact_diam (S.pt_spec s).1 (S.pt_spec t).1

/-- The derivative of the potential along the boundary. -/
theorem hasDerivAt_pot (θ : ℝ) : HasDerivAt (fun θ => pot q K (pt K θ))
    (-((q - 1)⁻¹ * curvRadius p q g K θ *
      ∫ b in (-π)..π, |b| ^ (q - 3) * regKernel (q - 3) (curvRadius p q g K) θ b)) θ := by
  have hβ : 0 < q - 3 := by linarith [S.hq]
  set ρ := curvRadius p q g K with hρ
  set β := q - 3
  have hρc : Continuous ρ := S.continuous_curvRadius
  have hρp : ∀ t, 0 < ρ t := S.curvRadius_pos
  obtain ⟨M, hM⟩ := S.curvRadius_bound
  have hM0 : 0 < M := (hρp 0).trans_le (hM 0)
  have hR := S.between.R_pos
  set f : ℝ → ℝ → ℝ := fun θ t =>
    ρ t * dkernel β (pt K t - pt K θ) (dir t) (dir (θ + π / 2)) with hf
  have hmeas : ∀ θ, Measurable (f θ) := fun θ => by
    have h1 : Measurable fun t => pt K t - pt K θ := (S.continuous_pt.sub continuous_const).measurable
    have h2 : Measurable dir := continuous_dir.measurable
    exact hρc.measurable.mul (((measurable_const.inner h2).mul (h1.norm.pow_const _)).add
      (measurable_const.mul (((h1.inner h2).mul (h1.inner measurable_const)).mul
        (h1.norm.pow_const _))))
  have hcont : ∀ θ, Continuous fun t =>
      ρ t * (⟪pt K t - pt K θ, dir t⟫ * ‖pt K t - pt K θ‖ ^ β) := fun θ =>
    S.continuous_kernel.comp (continuous_const.prodMk continuous_id)
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 2 * π) (x₀ := θ) (s := univ)
    (F := fun θ t => ρ t * (⟪pt K t - pt K θ, dir t⟫ * ‖pt K t - pt K θ‖ ^ β))
    (F' := fun θ t => -ρ θ * f θ t) (bound := fun _ => M * (M * ((1 + β) * (2 * R) ^ β)))
    univ_mem (Eventually.of_forall fun θ => (hcont θ).aestronglyMeasurable)
    ((hcont θ).intervalIntegrable _ _)
    ((hmeas θ).const_mul _).aestronglyMeasurable
    (Eventually.of_forall fun t _ θ _ => by
      rw [norm_eq_abs, abs_mul, abs_neg, abs_of_pos (hρp θ), hf, abs_mul, abs_of_pos (hρp t)]
      refine mul_le_mul (hM θ) (mul_le_mul (hM t) ((dkernel_bound hβ _ (norm_dir _)
        (norm_dir _)).trans ?_) (abs_nonneg _) hM0.le) (mul_nonneg (hρp t).le (abs_nonneg _)) hM0.le
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (S.norm_pt_sub_le _ _) hβ.le)
        (by linarith))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ θ _ => by
      have hw : HasDerivAt (fun s => pt K t - pt K s) (-(ρ θ • dir (θ + π / 2))) θ :=
        (S.hasDerivAt_pt θ).const_sub _
      refine ((hasDerivAt_kernel hβ hw (dir t)).const_mul (ρ t)).congr_deriv ?_
      rw [hf]
      simp only [dkernel, inner_neg_left, inner_neg_right, real_inner_smul_left,
        real_inner_smul_right]
      ring)).2
  have h1 : (fun θ => pot q K (pt K θ)) = fun θ => (q - 1)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      ρ t * (⟪pt K t - pt K θ, dir t⟫ * ‖pt K t - pt K θ‖ ^ β) := funext S.pot_pt
  rw [h1]
  refine (hD.const_mul _).congr_deriv ?_
  have hper : Function.Periodic (f θ) (2 * π) := fun t => by
    have h1 : ρ (t + 2 * π) = ρ t := S.curvRadius_periodic t
    simp only [hf]
    rw [S.pt_periodic t, dir_periodic t, h1]
  have h2 : ∫ t in (0 : ℝ)..2 * π, f θ t = ∫ b in (-π)..π, |b| ^ β * regKernel β ρ θ b := by
    have a1 := hper.intervalIntegral_add_eq 0 (θ + -π)
    rw [zero_add, show θ + -π + 2 * π = θ + π by ring,
      ← intervalIntegral.integral_comp_add_left] at a1
    rw [a1]
    refine intervalIntegral.integral_congr fun b _ => ?_
    simp only [hf, regKernel]
    rw [S.pt_sub, dkernel_smul hβ]; ring
  rw [intervalIntegral.integral_const_mul, h2]; ring

theorem contDiff_pot {n : ℕ} (h : ContDiff ℝ n (curvRadius p q g K)) :
    ContDiff ℝ (n + 1) fun θ => pot q K (pt K θ) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun θ => (S.hasDerivAt_pot θ).differentiableAt, fun h => by simp at h, ?_⟩
  rw [funext fun θ => (S.hasDerivAt_pot θ).deriv]
  exact ((contDiff_const.mul h).mul
    (contDiff_regIntegral (by linarith [S.hq]) h S.curvRadius_pos)).neg

theorem contDiff_pt {n : ℕ} (h : ContDiff ℝ n (curvRadius p q g K)) :
    ContDiff ℝ (n + 1) (pt K) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun θ => (S.hasDerivAt_pt θ).differentiableAt, fun h => by simp at h, ?_⟩
  rw [funext fun θ => (S.hasDerivAt_pt θ).deriv]
  exact h.smul (contDiff_dir.comp (by fun_prop))

/-- The radius of curvature is as smooth as the density. -/
theorem contDiff_curvRadius {n : ℕ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (curvRadius p q g K) := by
  induction n with
  | zero => exact contDiff_zero.2 S.continuous_curvRadius
  | succ n ih =>
    have hR := ih (hg.of_le (by exact_mod_cast n.le_succ))
    have hs : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) fun t => supp K (dir t) := by
      rw [← funext S.inner_pt]
      exact (S.contDiff_pt hR).inner ℝ contDiff_dir
    have hw : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) (wt p q K) :=
      (hs.rpow_const_of_ne fun t => (S.supp_pos t).ne').mul (contDiff_const.mul (S.contDiff_pot hR))
    exact (contDiff_const.mul hg).div (hw.mul hs) fun t => (mul_pos (S.wt_pos t) (S.supp_pos t)).ne'

/-- A `C ^ n` density has `C ^ (n + 1)` boundary parametrisation by the normal. -/
theorem contDiff_pt_of_density {n : ℕ} (hg : ContDiff ℝ n g) : ContDiff ℝ (n + 1) (pt K) :=
  S.contDiff_pt (S.contDiff_curvRadius hg)

/-- The support function for a smooth density is smooth. -/
theorem contDiff_supp (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun t => supp K (dir t) := by
  rw [contDiff_infty]
  intro n
  rw [← funext S.inner_pt]
  exact ((S.contDiff_pt_of_density (hg.of_le (by exact_mod_cast le_top))).of_le
    (by exact_mod_cast n.le_succ)).inner ℝ contDiff_dir

/-- The equation for the support function: the radius of curvature is `h'' + h`. -/
theorem supp_ode (t : ℝ) :
    deriv (deriv fun t => supp K (dir t)) t + supp K (dir t) = curvRadius p q g K t := by
  rw [funext fun θ => (S.hasDerivAt_supp θ).deriv]
  have h1 : HasDerivAt (fun s => dir (s + π / 2)) (dir (t + π / 2 + π / 2)) t :=
    HasDerivAt.comp_add_const t (π / 2) (hasDerivAt_dir _)
  rw [((S.hasDerivAt_pt t).inner ℝ h1).deriv, real_inner_smul_left, inner_dir_dir, sub_self,
    cos_zero, ← S.inner_pt t]
  have h2 : dir (t + π / 2 + π / 2) = -dir t := by
    ext i; fin_cases i <;> simp [dir, cos_add_pi_div_two, sin_add_pi_div_two]
  rw [h2, inner_neg_right]; ring

end CircleSolution
end PlanarPacking
