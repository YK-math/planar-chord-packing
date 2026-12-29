module
public import PlanarPacking.Sector

/-!
# Solutions for a continuous positive density: the equation for the support function
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The radius of curvature prescribed by the density `g`. -/
noncomputable def curvRadius (p q : ℝ) (g : ℝ → ℝ) (K : Set Plane) (t : ℝ) : ℝ :=
  2 * g t / (wt p q K t * supp K (dir t))

namespace CircleSolution
variable {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane} (S : CircleSolution p q g r R K)
include S

theorem exists_small : ∃ ε > 0, ∀ τ : ℝ, 0 ≤ τ → τ < ε →
    τ < π / 2 ∧ R * sin τ ≤ r * cos τ := by
  have h : ∀ᶠ τ : ℝ in 𝓝 0, R * sin τ < r * cos τ := by
    refine (by fun_prop : Continuous fun τ => R * sin τ).continuousAt.eventually_lt
      (by fun_prop : Continuous fun τ => r * cos τ).continuousAt ?_
    simpa using S.between.pos
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min ε (π / 2), lt_min hε (by positivity), fun τ h0 h1 => ⟨h1.trans_le (min_le_right _ _),
    (h ?_).le⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact h1.trans_le (min_le_left _ _)

/-- Both bounds for the increment of the slope of the support points. -/
theorem slope_bounds (a : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) : ∀ᶠ b in 𝓝[>] a,
    2 * (g a * (1 - η)) / (wt p q K a * (1 + η) * supp K (dir a) ^ 2) ≤
        (cY K a b / cX K a b - cY K a a / cX K a a) / (b - a) ∧
      (cY K a b / cX K a b - cY K a a / cX K a a) / (b - a) ≤
        2 * (g a * (1 + η)) / (wt p q K a * (1 - η) * (supp K (dir a) * (1 - η)) ^ 2) := by
  have hh := S.supp_pos a
  have hw := S.wt_pos a
  have hg := S.pos a
  set h := supp K (dir a) with hdef
  set w := wt p q K a with hwdef
  have h1η : 0 < 1 - η := by linarith
  have ev : ∀ᶠ t in 𝓝 a, h * (1 - η) < cX K a t ∧ w * (1 - η) < wt p q K t ∧
      wt p q K t < w * (1 + η) ∧ g a * (1 - η) < g t ∧ g t < g a * (1 + η) := by
    refine ((S.continuous_cX a).continuousAt.eventually_const_lt ?_).and
      ((S.continuous_wt.continuousAt.eventually_const_lt ?_).and
      ((S.continuous_wt.continuousAt.eventually_lt_const ?_).and
      ((S.cont.continuousAt.eventually_const_lt ?_).and
      (S.cont.continuousAt.eventually_lt_const ?_))))
    · rw [S.cX_self]; exact mul_lt_of_lt_one_right hh (by linarith)
    · exact mul_lt_of_lt_one_right hw (by linarith)
    · exact lt_mul_of_one_lt_right hw (by linarith)
    · exact mul_lt_of_lt_one_right hg (by linarith)
    · exact lt_mul_of_one_lt_right hg (by linarith)
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨ε', hε', hsm⟩ := S.exists_small
  have hm : 0 < h * (1 - η) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right a (lt_min hε hε'))] with b hb
  have hab : a < b := hb.1
  have hb1 : b - a < ε := by linarith [hb.2, min_le_left ε ε']
  have hb2 : b - a < ε' := by linarith [hb.2, min_le_right ε ε']
  have hev' : ∀ t ∈ Icc a b, _ := fun t ht => hev (y := t) (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  have hX : ∀ t ∈ Icc a b, 0 < cX K a t := fun t ht => hm.trans (hev' t ht).1
  have hmono : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      cY K a s / cX K a s ≤ cY K a t / cX K a t := fun s hs t ht hst => by
    obtain ⟨k1, k2⟩ := hsm (t - s) (by linarith) (by linarith [ht.2, hs.1])
    exact S.slope_mono (hX s hs) (hX t ht) (S.cross_nonneg hst (by linarith) k2)
  have ha' : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb' : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hπ : b < a + 2 * π := by
    have := (hsm (b - a) (by linarith) hb2).1; linarith [pi_pos]
  set Δ := cY K a b / cX K a b - cY K a a / cX K a a with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (hmono a ha' b hb' hab.le)
  have u := S.sector_upper hX fun t ht => ⟨hmono a ha' t ht ht.1, hmono t ht b hb' ht.2⟩
  have l := S.sector_lower hab.le hm fun t ht => (hev' t ht).1.le
  have mu := S.mass_upper hab.le hπ (fun t ht => (hev' t ht).2.2.1.le)
    fun t ht => (hev' t ht).2.2.2.1.le
  have ml := S.mass_lower hab.le hπ (fun t ht => (hev' t ht).2.1.le)
    fun t ht => (hev' t ht).2.2.2.2.le
  rw [← hdef, ← hΔ] at u
  rw [← hΔ] at l
  have hba : 0 < b - a := by linarith
  constructor
  · have k := mu.trans (mul_le_mul_right u _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
    rw [div_le_div_iff₀ (by positivity) hba]
    linarith
  · have k := (mul_le_mul_right l _).trans ml
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
    rw [div_le_div_iff₀ hba (by positivity)]
    linarith

theorem slope_deriv (a : ℝ) : HasDerivWithinAt (fun t => cY K a t / cX K a t)
    (2 * g a / (wt p q K a * supp K (dir a) ^ 2)) (Ioi a) a := by
  have hh := S.supp_pos a
  have hw := S.wt_pos a
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  set h := supp K (dir a)
  set w := wt p q K a
  have e : ∀ b, slope (fun t => cY K a t / cX K a t) a b =
      (cY K a b / cX K a b - cY K a a / cX K a a) / (b - a) := fun b => by
    rw [slope_def_field]
  simp only [funext e]
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using hη
  rw [tendsto_order]
  constructor
  · intro A hA
    have c : ContinuousAt (fun η : ℝ => 2 * (g a * (1 - η)) / (w * (1 + η) * h ^ 2)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hw.ne', hh.ne'])
    have c1 : ∀ᶠ η in 𝓝 0, A < 2 * (g a * (1 - η)) / (w * (1 + η) * h ^ 2) :=
      c.eventually_const_lt (by simpa using hA)
    obtain ⟨η, h1, h2⟩ := ((c1.filter_mono nhdsWithin_le_nhds).and hη).exists
    filter_upwards [S.slope_bounds a h2.1 h2.2] with b hb using h1.trans_le hb.1
  · intro A hA
    have c : ContinuousAt (fun η : ℝ => 2 * (g a * (1 + η)) / (w * (1 - η) * (h * (1 - η)) ^ 2)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hw.ne', hh.ne'])
    have c1 : ∀ᶠ η in 𝓝 0, 2 * (g a * (1 + η)) / (w * (1 - η) * (h * (1 - η)) ^ 2) < A :=
      c.eventually_lt_const (by simpa using hA)
    obtain ⟨η, h1, h2⟩ := ((c1.filter_mono nhdsWithin_le_nhds).and hη).exists
    filter_upwards [S.slope_bounds a h2.1 h2.2] with b hb using hb.2.trans_lt h1

theorem cX_deriv (a : ℝ) : HasDerivWithinAt (cX K a) 0 (Ioi a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have h1 : Tendsto (fun b => tan (b - a) / (b - a)) (𝓝[>] a) (𝓝 1) := by
    have hd : HasDerivAt (fun b => tan (b - a)) 1 a := by
      refine HasDerivAt.comp_sub_const a a ?_
      rw [sub_self]
      simpa using hasDerivAt_tan (x := 0) (by simp)
    have := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hd.hasDerivWithinAt (s := Ioi a))
    refine this.congr fun b => ?_
    rw [slope_def_field, sub_self, tan_zero, sub_zero]
  have h2 : Tendsto (fun b => cY K a b - cY K a a) (𝓝[>] a) (𝓝 0) := by
    have h : Tendsto (fun b => cY K a b - cY K a a) (𝓝 a) (𝓝 (cY K a a - cY K a a)) :=
      ((S.continuous_cY a).sub (continuous_const (y := cY K a a))).tendsto a
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := (h2.mul h1).neg
  rw [zero_mul, neg_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right a (by positivity : 0 < π / 2))] with b hb
    obtain ⟨k1, k2, k3⟩ := S.increment hb.1.le hb.2
    have hc : 0 < cos (b - a) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hb.1], by linarith [hb.2]⟩
    have hba : 0 < b - a := by linarith [hb.1]
    rw [slope_def_field, ← mul_div_assoc, ← neg_div, div_le_div_iff_of_pos_right hba, tan_eq_sin_div_cos,
      ← mul_div_assoc, neg_le, neg_sub, le_div_iff₀ hc]
    exact k3
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hba : 0 < b - a := sub_pos.2 hb
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by rw [S.cX_self]; linarith [S.cX_le a b]) hba.le

theorem curvRadius_pos (t : ℝ) : 0 < curvRadius p q g K t :=
  div_pos (mul_pos two_pos (S.pos t)) (mul_pos (S.wt_pos t) (S.supp_pos t))

theorem continuous_curvRadius : Continuous (curvRadius p q g K) :=
  (S.cont.const_mul 2).div (S.continuous_wt.mul S.continuous_supp) fun t =>
    (mul_pos (S.wt_pos t) (S.supp_pos t)).ne'

theorem pt_right_deriv (a : ℝ) :
    HasDerivWithinAt (pt K) (curvRadius p q g K a • dir (a + π / 2)) (Ioi a) a := by
  have hX := S.cX_deriv a
  have hY := (S.slope_deriv a).mul hX
  have hev : ∀ᶠ t in 𝓝[>] a, cY K a t = cY K a t / cX K a t * cX K a t := by
    have : ∀ᶠ t in 𝓝 a, 0 < cX K a t := (S.continuous_cX a).continuousAt.eventually_const_lt (by
      rw [S.cX_self]; exact S.supp_pos a)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with t ht
    rw [div_mul_cancel₀ _ ht.ne']
  have ha : cY K a a = cY K a a / cX K a a * cX K a a := by
    rw [div_mul_cancel₀]; rw [S.cX_self]; exact (S.supp_pos a).ne'
  have hY' := hY.congr_of_eventuallyEq hev ha
  have h := (hX.smul_const (dir a)).add (hY'.smul_const (dir (a + π / 2)))
  refine (h.congr (fun t _ => ?_) ?_).congr_deriv ?_
  · rw [pt_eq_fr a t, fr_eq]; rfl
  · rw [pt_eq_fr a a, fr_eq]; rfl
  · have hh := S.supp_pos a
    have hw := S.wt_pos a
    rw [zero_smul, zero_add, mul_zero, add_zero, S.cX_self, curvRadius]
    congr 1
    field_simp

/-- **The equation of the support points.** -/
theorem hasDerivAt_pt (a : ℝ) :
    HasDerivAt (pt K) (curvRadius p q g K a • dir (a + π / 2)) a := by
  have hc : Continuous fun t => curvRadius p q g K t • dir (t + π / 2) :=
    S.continuous_curvRadius.smul (continuous_dir.comp (by fun_prop))
  have h : ∀ b, pt K b = pt K 0 + ∫ t in (0 : ℝ)..b, curvRadius p q g K t • dir (t + π / 2) := by
    intro b
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right S.continuous_pt.continuousOn
      (fun t _ => S.pt_right_deriv t) (hc.intervalIntegrable _ _)]
    abel
  rw [funext h]
  exact (hc.integral_hasStrictDerivAt 0 a).hasDerivAt.const_add _

theorem hasDerivAt_supp (a : ℝ) :
    HasDerivAt (fun t => supp K (dir t)) ⟪pt K a, dir (a + π / 2)⟫ a := by
  have hd : ∀ t, HasDerivAt dir (dir (t + π / 2)) t := fun t => by
    have h := ((hasDerivAt_cos t).smul_const (dir 0)).add
      ((hasDerivAt_sin t).smul_const (dir (0 + π / 2)))
    have e : ∀ s, dir s = cos s • dir 0 + sin s • dir (0 + π / 2) := fun s => by
      rw [← dir_add_eq, zero_add]
    rw [funext e]
    refine h.congr_deriv ?_
    simp only [cos_add_pi_div_two, sin_add_pi_div_two]
  have e : (fun t => supp K (dir t)) = fun t => ⟪pt K t, dir t⟫ :=
    funext fun t => (S.inner_pt t).symm
  rw [e]
  refine ((S.hasDerivAt_pt a).inner ℝ (hd a)).congr_deriv ?_
  have h0 : ⟪dir (a + π / 2), dir a⟫ = 0 := by
    have := inner_fr_dir a (0, 1)
    rwa [fr_eq, zero_smul, one_smul, zero_add] at this
  rw [real_inner_smul_left, h0, mul_zero, add_zero]

end CircleSolution
end PlanarPacking
