module
public import PlanarPacking.Derivative

/-!
# Solutions for a continuous positive density: the potential as a boundary integral
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

theorem inner_dir_dir (s t : ℝ) : ⟪dir s, dir t⟫ = cos (s - t) := by
  simp [dir, PiLp.inner_apply, Fin.sum_univ_two, cos_sub]; ring

/-- The mean of `ρ • dir (· + π / 2)` between `θ` and `θ + b`. -/
noncomputable def chordQuot (ρ : ℝ → ℝ) (θ b : ℝ) : Plane :=
  ∫ u in (0 : ℝ)..1, ρ (θ + u * b) • dir (θ + u * b + π / 2)

theorem chordQuot_inner_pos {ρ : ℝ → ℝ} (hc : Continuous ρ) (hp : ∀ t, 0 < ρ t) (θ : ℝ) {b : ℝ}
    (hb : |b| ≤ π) : 0 < ⟪dir (θ + b / 2 + π / 2), chordQuot ρ θ b⟫ := by
  have hcont : Continuous fun u : ℝ => ρ (θ + u * b) • dir (θ + u * b + π / 2) :=
    (hc.comp (by fun_prop)).smul (continuous_dir.comp (by fun_prop))
  have h1 := (innerSL ℝ (dir (θ + b / 2 + π / 2))).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  simp only [innerSL_apply_apply] at h1
  rw [chordQuot, ← h1]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_const.inner hcont).intervalIntegrable _ _) (fun u hu => ?_) one_pos
  rw [real_inner_smul_right, inner_dir_dir]
  refine mul_pos (hp _) (cos_pos_of_mem_Ioo ?_)
  have e : θ + b / 2 + π / 2 - (θ + u * b + π / 2) = (1 / 2 - u) * b := by ring
  rw [e, mem_Ioo, ← abs_lt, abs_mul]
  have h2 : |1 / 2 - u| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have hpi := pi_pos
  nlinarith [abs_nonneg (1 / 2 - u), abs_nonneg b]

theorem chordQuot_ne_zero {ρ : ℝ → ℝ} (hc : Continuous ρ) (hp : ∀ t, 0 < ρ t) (θ : ℝ) {b : ℝ}
    (hb : |b| ≤ π) : chordQuot ρ θ b ≠ 0 := fun h => by
  have := chordQuot_inner_pos hc hp θ hb
  rw [h, inner_zero_right] at this
  exact lt_irrefl _ this

theorem isOuterNormal_translate {K : Set Plane} {z w u : Plane} :
    IsOuterNormal ((z + ·) ⁻¹' K) w u ↔ IsOuterNormal K (z + w) u := by
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · have := h (y - z) (by simpa using hy)
    rw [inner_sub_left] at this
    rw [inner_add_left]; linarith
  · have := h (z + y) hy
    rw [inner_add_left, inner_add_left] at this
    linarith

theorem exists_dir_eq {u : Plane} (hu : ‖u‖ = 1) : ∃ t ∈ Ioc 0 (2 * π), dir t = u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [hu, Fin.sum_univ_two, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs] at this
    linarith
  set c : ℂ := ⟨u 0, u 1⟩ with hc
  have hn : ‖c‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]; linarith
  have h2 : dir c.arg = u := by
    have a := Complex.norm_mul_cos_arg c
    have b := Complex.norm_mul_sin_arg c
    rw [hn, one_mul] at a b
    ext i; fin_cases i
    · simpa [dir] using a
    · simpa [dir] using b
  obtain ⟨t, ht, h⟩ := dir_periodic.exists_mem_Ioc two_pi_pos c.arg 0
  exact ⟨t, by simpa using ht, by rw [← h, h2]⟩

namespace CircleSolution
variable {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane} (S : CircleSolution p q g r R K)
include S

theorem pt_sub (θ b : ℝ) :
    pt K (θ + b) - pt K θ = b • chordQuot (curvRadius p q g K) θ b := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => pt K (θ + u * b))
      (b • (curvRadius p q g K (θ + u * b) • dir (θ + u * b + π / 2))) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => θ + u * b) b u := by
      simpa using ((hasDerivAt_id u).mul_const b).const_add θ
    exact (S.hasDerivAt_pt (θ + u * b)).scomp u h1
  have hcont : Continuous fun u : ℝ =>
      b • (curvRadius p q g K (θ + u * b) • dir (θ + u * b + π / 2)) :=
    ((S.continuous_curvRadius.comp (by fun_prop)).smul
      (continuous_dir.comp (by fun_prop))).const_smul b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at h
  rw [chordQuot, h]; simp

theorem pt_ne {θ b : ℝ} (h0 : b ≠ 0) (hb : |b| ≤ π) : pt K (θ + b) ≠ pt K θ := fun h => by
  have := S.pt_sub θ b
  rw [h, sub_self] at this
  exact smul_ne_zero h0 (chordQuot_ne_zero S.continuous_curvRadius S.curvRadius_pos θ hb) this.symm

theorem injOn_pt : InjOn (pt K) (Ioc 0 (2 * π)) := by
  have key : ∀ s ∈ Ioc 0 (2 * π), ∀ t ∈ Ioc 0 (2 * π), s < t → pt K s ≠ pt K t := by
    intro s hs t ht hst h
    rcases le_or_gt (t - s) π with hb | hb
    · refine S.pt_ne (θ := s) (b := t - s) (by linarith) ?_ (by rw [add_sub_cancel, h])
      rwa [abs_of_pos (by linarith)]
    · refine S.pt_ne (θ := t) (b := s + 2 * π - t) (by linarith [hs.1, ht.2]) ?_ ?_
      · rw [abs_of_pos (by linarith [hs.1, ht.2])]; linarith
      · have h2 : pt K (s + 2 * π) = pt K s := S.pt_periodic s
        rw [add_sub_cancel, h2, h]
  intro s hs t ht h
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (key s hs t ht h1)
  · exact h1
  · exact absurd h.symm (key t ht s hs h1)

theorem translate {z : Plane} (hz : z ∈ interior K) :
    ∃ r' R', Between r' R' ((z + ·) ⁻¹' K) := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  refine ⟨ε / 2, R + ‖z‖, by positivity, ?_, S.between.closed.preimage (by fun_prop), ?_, ?_⟩
  · exact S.between.convex.translate_preimage_right z
  · intro w hw
    refine (interior_subset (h ?_) : z + w ∈ K)
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
  · intro w hw
    have := S.between.norm_le hw
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖(z + w) - z‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

theorem inner_pt_sub_pos {z : Plane} (hz : z ∈ interior K) (t : ℝ) :
    0 < ⟪pt K t - z, dir t⟫ := by
  obtain ⟨r', R', B⟩ := S.translate hz
  have h : IsOuterNormal ((z + ·) ⁻¹' K) (pt K t - z) (dir t) := by
    rw [isOuterNormal_translate, add_sub_cancel]; exact (S.pt_spec t).2
  exact B.pos.trans_le (B.r_le_inner h)

/-- The set of directions and scales covers the body once. -/
theorem cone_param {z : Plane} (hz : z ∈ interior K) :
    InjOn (fun x : ℝ × ℝ => x.1 • (pt K x.2 - z)) (Ioc 0 1 ×ˢ Ioc 0 (2 * π)) ∧
      (fun x : ℝ × ℝ => x.1 • (pt K x.2 - z)) '' (Ioc 0 1 ×ˢ Ioc 0 (2 * π)) =
        ((z + ·) ⁻¹' K) \ {0} := by
  obtain ⟨r', R', B⟩ := S.translate hz
  have hN : ∀ t, IsOuterNormal ((z + ·) ⁻¹' K) (pt K t - z) (dir t) := fun t => by
    rw [isOuterNormal_translate, add_sub_cancel]; exact (S.pt_spec t).2
  have hF : ∀ t, pt K t - z ∈ frontier ((z + ·) ⁻¹' K) := fun t =>
    Between.mem_frontier_of_normal (by simpa using (S.pt_spec t).1) (hN t)
  constructor
  · rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
    simp only at h hs ht hs' ht'
    obtain ⟨a1, a2⟩ := B.rad_smul (hF t) hs.1
    obtain ⟨b1, b2⟩ := B.rad_smul (hF t') hs'.1
    rw [h] at a1 a2
    have e1 : s = s' := a1.symm.trans b1
    have e2 : pt K t = pt K t' := sub_left_injective (a2.symm.trans b2)
    rw [e1, S.injOn_pt ht ht' e2]
  · ext w; constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      simp only at hs ht ⊢
      obtain ⟨a1, a2⟩ := B.rad_smul (hF t) hs.1
      refine ⟨B.gauge_le_one_iff.1 (a1.le.trans hs.2), fun h0 => ?_⟩
      rw [mem_singleton_iff] at h0
      rw [h0, gauge_zero] at a1
      exact hs.1.ne a1
    · rintro ⟨hw, h0⟩
      have h0' : w ≠ 0 := h0
      have hr := B.rad_mem h0'
      obtain ⟨u, hu⟩ := B.exists_normal hr
      obtain ⟨t, ht, rfl⟩ := exists_dir_eq hu.1
      have h2 : z + rad ((z + ·) ⁻¹' K) w = pt K t :=
        S.eq_pt (B.frontier_subset hr) (isOuterNormal_translate.1 hu)
      refine ⟨(gauge ((z + ·) ⁻¹' K) w, t), ⟨⟨B.gauge_pos h0', B.gauge_le_one_iff.2 hw⟩, ht⟩, ?_⟩
      simp only
      rw [← h2, add_sub_cancel_left, rad, smul_smul, mul_inv_cancel₀ (B.gauge_pos h0').ne',
        one_smul]

theorem integral_cone {z : Plane} (hz : z ∈ interior K) (F : Plane → ℝ) :
    ∫ w in (z + ·) ⁻¹' K, F w = ∫ x in Ioc (0 : ℝ) 1 ×ˢ Ioc 0 (2 * π),
      (x.1 * (curvRadius p q g K x.2 * ⟪pt K x.2 - z, dir x.2⟫)) * F (x.1 • (pt K x.2 - z)) := by
  obtain ⟨hinj, himg⟩ := S.cone_param hz
  set X : ℝ → ℝ := fun t => ⟪pt K t - z, dir 0⟫ with hX
  set Y : ℝ → ℝ := fun t => ⟪pt K t - z, dir (0 + π / 2)⟫ with hY
  set ρ := curvRadius p q g K with hρ
  set ψ : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 * X x.2, x.1 * Y x.2) with hψ
  have hfr : ∀ x : ℝ × ℝ, fr 0 (ψ x) = x.1 • (pt K x.2 - z) := fun x => by
    rw [eq_fr 0 (pt K x.2 - z), smul_fr]
  have hemb : MeasurableEmbedding (fr 0) := by
    exact measurableEmbedding_toPl.comp (measurableEmbedding_rot 0)
  have hdX : ∀ t, HasDerivAt X (ρ t * cos (t + π / 2)) t := fun t => by
    have := ((S.hasDerivAt_pt t).sub_const z).inner ℝ (hasDerivAt_const t (dir 0))
    refine this.congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, inner_dir_dir, sub_zero]
  have hdY : ∀ t, HasDerivAt Y (ρ t * cos t) t := fun t => by
    have := ((S.hasDerivAt_pt t).sub_const z).inner ℝ (hasDerivAt_const t (dir (0 + π / 2)))
    refine this.congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, inner_dir_dir]
    congr 2; ring
  set ψ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun x =>
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![X x.2, x.1 * (ρ x.2 * cos (x.2 + π / 2)); Y x.2, x.1 * (ρ x.2 * cos x.2)]).toContinuousLinearMap
    with hψ'
  have hd : ∀ x, HasFDerivAt ψ (ψ' x) x := fun x => by
    rw [hψ']
    simp only
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    convert! HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasFDerivAt_fst.mul ((hdX x.2).comp_hasFDerivAt x hasFDerivAt_snd))
      (hasFDerivAt_fst.mul ((hdY x.2).comp_hasFDerivAt x hasFDerivAt_snd)) using 2 <;>
    simp [smul_smul, add_comm]
  have hdet : ∀ x, (ψ' x).det = x.1 * (ρ x.2 * ⟪pt K x.2 - z, dir x.2⟫) := fun x => by
    have e : ⟪pt K x.2 - z, dir x.2⟫ = cos x.2 * X x.2 + sin x.2 * Y x.2 := by
      have := dir_add_eq 0 x.2
      rw [zero_add] at this
      rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hψ', e]
    simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
      cos_add_pi_div_two]
    ring
  have hS : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 (2 * π)) := measurableSet_Ioc.prod measurableSet_Ioc
  have himg' : ((z + ·) ⁻¹' K) \ {0} = fr 0 '' (ψ '' (Ioc 0 1 ×ˢ Ioc 0 (2 * π))) := by
    rw [← himg, image_image]
    exact image_congr fun x _ => (hfr x).symm
  have hinj' : InjOn ψ (Ioc 0 1 ×ˢ Ioc 0 (2 * π)) := fun x hx y hy h => hinj hx hy (by
    simp only; rw [← hfr, ← hfr, h])
  have h0 : ((z + ·) ⁻¹' K) =ᵐ[volume] (((z + ·) ⁻¹' K) \ {0} : Set Plane) :=
    (diff_null_ae_eq_self (measure_singleton 0)).symm
  rw [setIntegral_congr_set h0, himg', (measurePreserving_fr 0).setIntegral_image_emb hemb,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS
      (fun x _ => (hd x).hasFDerivWithinAt) hinj']
  refine setIntegral_congr_fun hS fun x hx => ?_
  beta_reduce
  rw [hdet, hfr, smul_eq_mul, abs_of_pos]
  exact mul_pos hx.1.1 (mul_pos (S.curvRadius_pos _) (S.inner_pt_sub_pos hz _))

theorem pot_interior {z : Plane} (hz : z ∈ interior K) : pot q K z =
    (q - 1)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      curvRadius p q g K t * (⟪pt K t - z, dir t⟫ * ‖pt K t - z‖ ^ (q - 3)) := by
  have hq := S.hq
  have e1 : pot q K z = ∫ w in (z + ·) ⁻¹' K, ‖w‖ ^ (q - 3) := by
    have := (measurePreserving_add_left volume z).setIntegral_preimage_emb
      (measurableEmbedding_addLeft z) (fun y => ‖z - y‖ ^ (q - 3)) K
    rw [pot, ← this]
    simp
  rw [e1, S.integral_cone hz, intervalIntegral.integral_of_le two_pi_pos.le]
  have e2 : ∫ s in Ioc (0 : ℝ) 1, s ^ (q - 2) = (q - 1)⁻¹ := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    rw [one_rpow, zero_rpow (by linarith), sub_zero, one_div]; congr 1; ring
  rw [← e2, volume_eq_prod, ← setIntegral_prod_mul]
  refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun x hx => ?_
  have h1 : 0 < x.1 := hx.1.1
  beta_reduce
  rw [norm_smul, norm_eq_abs, abs_of_pos h1, mul_rpow h1.le (norm_nonneg _),
    show q - 2 = 1 + (q - 3) by ring, rpow_add h1, rpow_one]
  ring

theorem continuous_kernel : Continuous fun x : Plane × ℝ =>
    curvRadius p q g K x.2 * (⟪pt K x.2 - x.1, dir x.2⟫ * ‖pt K x.2 - x.1‖ ^ (q - 3)) := by
  have h1 : Continuous fun x : Plane × ℝ => pt K x.2 - x.1 :=
    (S.continuous_pt.comp continuous_snd).sub continuous_fst
  exact (S.continuous_curvRadius.comp continuous_snd).mul
    ((h1.inner (continuous_dir.comp continuous_snd)).mul
      (h1.norm.rpow_const fun _ => Or.inr (by linarith [S.hq])))

/-- The potential at a boundary point as an integral over the boundary. -/
theorem pot_pt (θ : ℝ) : pot q K (pt K θ) =
    (q - 1)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      curvRadius p q g K t * (⟪pt K t - pt K θ, dir t⟫ * ‖pt K t - pt K θ‖ ^ (q - 3)) := by
  set x : ℕ → Plane := fun n => (1 - 1 / ((n : ℝ) + 1)) • pt K θ with hx
  have hlim0 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  have hlim : Tendsto x atTop (𝓝 (pt K θ)) := by
    have := hlim0.smul_const (pt K θ)
    rwa [one_smul] at this
  have hmem : ∀ n, x n ∈ interior K := fun n => by
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have := S.between.convex.combo_interior_self_mem_interior S.between.zero_mem_interior
      (S.pt_spec θ).1 hp (by linarith : 0 ≤ 1 - 1 / ((n : ℝ) + 1)) (by ring)
    simpa [hx] using this
  have h1 : Tendsto (fun n => pot q K (x n)) atTop (𝓝 (pot q K (pt K θ))) :=
    (S.continuousOn_pot _ (S.pt_spec θ).1).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => interior_subset (hmem n)⟩)
  have h2 : Continuous fun z : Plane => (q - 1)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
      curvRadius p q g K t * (⟪pt K t - z, dir t⟫ * ‖pt K t - z‖ ^ (q - 3)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => curvRadius p q g K t * (⟪pt K t - z, dir t⟫ * ‖pt K t - z‖ ^ (q - 3)))
      S.continuous_kernel 0 (2 * π)).const_mul _
  refine tendsto_nhds_unique h1 (((h2.tendsto _).comp hlim).congr fun n => ?_)
  exact (S.pot_interior (hmem n)).symm

end CircleSolution
end PlanarPacking
