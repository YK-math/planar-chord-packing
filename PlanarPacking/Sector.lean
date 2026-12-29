module
public import PlanarPacking.Strict

/-!
# Solutions for a continuous positive density: the support points are differentiable
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The determinant of two vectors. -/
def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

theorem cross_frame (θ : ℝ) (x y : Plane) : cross x y =
    ⟪x, dir θ⟫ * ⟪y, dir (θ + π / 2)⟫ - ⟪x, dir (θ + π / 2)⟫ * ⟪y, dir θ⟫ := by
  have h := sin_sq_add_cos_sq θ
  simp [cross, dir, cos_add_pi_div_two, sin_add_pi_div_two, PiLp.inner_apply, Fin.sum_univ_two]
  linear_combination -(x 0 * y 1 - x 1 * y 0) * h

theorem dir_add_eq (s τ : ℝ) : dir (s + τ) = cos τ • dir s + sin τ • dir (s + π / 2) := by
  ext i
  fin_cases i <;> simp [dir, cos_add_pi_div_two, sin_add_pi_div_two, cos_add, sin_add] <;> ring

/-- The density of the chord measure with respect to the area below a boundary point, as a function
of the angle of the normal. -/
noncomputable def wt (p q : ℝ) (K : Set Plane) (t : ℝ) : ℝ :=
  supp K (dir t) ^ (-p) * (4 * pot q K (pt K t))

/-- The first coordinate of the support points in the frame of angle `a`. -/
noncomputable def cX (K : Set Plane) (a t : ℝ) : ℝ := ⟪pt K t, dir a⟫

/-- The second coordinate of the support points in the frame of angle `a`. -/
noncomputable def cY (K : Set Plane) (a t : ℝ) : ℝ := ⟪pt K t, dir (a + π / 2)⟫

namespace CircleSolution
variable {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane} (S : CircleSolution p q g r R K)
include S

theorem supp_pos (t : ℝ) : 0 < supp K (dir t) :=
  S.between.pos.trans_le (S.between.r_le_supp (norm_dir t))

theorem continuous_supp : Continuous fun t => supp K (dir t) := by
  have : (fun t => supp K (dir t)) = fun t => ⟪pt K t, dir t⟫ := funext fun t => (S.inner_pt t).symm
  rw [this]; exact S.continuous_pt.inner continuous_dir

theorem continuousOn_pot : ContinuousOn (pot q K) K := by
  rw [continuousOn_iff_continuous_restrict, continuous_iff_seqContinuous]
  intro x x₀ hx
  exact pot_tendsto (fun _ => S.between) S.between S.between.conv_const S.hq (fun n => (x n).2)
    ((continuous_subtype_val.tendsto _).comp hx)

theorem continuous_potPt : Continuous fun t => pot q K (pt K t) :=
  S.continuousOn_pot.comp_continuous S.continuous_pt fun t => (S.pt_spec t).1

theorem potPt_pos (t : ℝ) : 0 < pot q K (pt K t) := S.between.pot_pos S.hq.le (S.pt_spec t).1

theorem continuous_wt : Continuous (wt p q K) :=
  (S.continuous_supp.rpow_const fun t => Or.inl (S.supp_pos t).ne').mul
    (S.continuous_potPt.const_mul 4)

theorem wt_pos (t : ℝ) : 0 < wt p q K t :=
  mul_pos (rpow_pos_of_pos (S.supp_pos t) _) (mul_pos (by norm_num) (S.potPt_pos t))

theorem continuous_cX (a : ℝ) : Continuous (cX K a) := S.continuous_pt.inner continuous_const

theorem continuous_cY (a : ℝ) : Continuous (cY K a) := S.continuous_pt.inner continuous_const

theorem cX_self (a : ℝ) : cX K a a = supp K (dir a) := S.inner_pt a

theorem cX_le (a t : ℝ) : cX K a t ≤ supp K (dir a) := S.between.le_supp (S.pt_spec t).1 _

theorem abs_cY_le (a t : ℝ) : |cY K a t| ≤ R := by
  have h := abs_real_inner_le_norm (pt K t) (dir (a + π / 2))
  rw [norm_dir, mul_one] at h
  exact h.trans (S.between.norm_le (S.pt_spec t).1)

omit S in
theorem pt_eq_fr (a t : ℝ) : pt K t = fr a (cX K a t, cY K a t) := eq_fr a (pt K t)

/-- The increment of the support point in the frame of the first angle. -/
theorem increment {s t : ℝ} (hst : s ≤ t) (ht : t < s + π / 2) :
    cX K s t ≤ cX K s s ∧ cY K s s ≤ cY K s t ∧
      (cX K s s - cX K s t) * cos (t - s) ≤ (cY K s t - cY K s s) * sin (t - s) := by
  have h1 : cX K s t ≤ cX K s s := by rw [S.cX_self]; exact S.cX_le s t
  have h2 : ⟪pt K s, dir t⟫ ≤ ⟪pt K t, dir t⟫ := (S.pt_spec t).2.2 _ (S.pt_spec s).1
  have h3 : dir t = cos (t - s) • dir s + sin (t - s) • dir (s + π / 2) := by
    rw [← dir_add_eq]; congr 1; ring
  rw [h3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right] at h2
  change cos (t - s) * cX K s s + sin (t - s) * cY K s s ≤
    cos (t - s) * cX K s t + sin (t - s) * cY K s t at h2
  have hc : 0 < cos (t - s) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have h4 : (cX K s s - cX K s t) * cos (t - s) ≤ (cY K s t - cY K s s) * sin (t - s) := by
    linarith
  refine ⟨h1, ?_, h4⟩
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs : 0 < sin (t - s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have h5 : 0 ≤ (cX K s s - cX K s t) * cos (t - s) := mul_nonneg (by linarith) hc.le
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_neg_of_pos (sub_neg.2 hcon) hs
    linarith

theorem cross_nonneg {s t : ℝ} (hst : s ≤ t) (ht : t < s + π / 2)
    (hR : R * sin (t - s) ≤ r * cos (t - s)) : 0 ≤ cross (pt K s) (pt K t) := by
  obtain ⟨h1, h2, h3⟩ := S.increment hst ht
  have hc : 0 < cos (t - s) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hX : r ≤ cX K s s := by rw [S.cX_self]; exact S.between.r_le_supp (norm_dir s)
  have hY := abs_le.1 (S.abs_cY_le s s)
  have hRp := S.between.R_pos
  rw [cross_frame s]
  change 0 ≤ cX K s s * cY K s t - cY K s s * cX K s t
  set A := cX K s s - cX K s t with hA
  set D := cY K s t - cY K s s with hD
  have e : cX K s s * cY K s t - cY K s s * cX K s t = cX K s s * D + cY K s s * A := by
    rw [hA, hD]; ring
  rw [e]
  have hA0 : 0 ≤ A := by linarith
  have hD0 : 0 ≤ D := by linarith
  have k1 : -R * (A * cos (t - s)) ≤ cY K s s * (A * cos (t - s)) :=
    mul_le_mul_of_nonneg_right hY.1 (by positivity)
  have k2 : R * (A * cos (t - s)) ≤ R * (D * sin (t - s)) := mul_le_mul_of_nonneg_left h3 hRp.le
  have k3 : D * (R * sin (t - s)) ≤ D * (r * cos (t - s)) := mul_le_mul_of_nonneg_left hR hD0
  have k4 : r * (D * cos (t - s)) ≤ cX K s s * (D * cos (t - s)) :=
    mul_le_mul_of_nonneg_right hX (by positivity)
  have : 0 ≤ (cX K s s * D + cY K s s * A) * cos (t - s) := by linarith
  exact nonneg_of_mul_nonneg_left this hc

theorem slope_mono {a s t : ℝ} (hs : 0 < cX K a s) (ht : 0 < cX K a t)
    (h : 0 ≤ cross (pt K s) (pt K t)) : cY K a s / cX K a s ≤ cY K a t / cX K a t := by
  rw [cross_frame a] at h
  change 0 ≤ cX K a s * cY K a t - cY K a s * cX K a t at h
  rw [div_le_div_iff₀ hs ht]; linarith

theorem nrm_eq {x : Plane} {t : ℝ} (hx : x ∈ frontier K \ corners K)
    (h : IsOuterNormal K x (dir t)) : nrm K x = dir t := by
  rw [nrm, indicator_of_mem hx]
  refine Between.gaussMap_eq ?_ h
  by_contra h'
  exact hx.2 ⟨hx.1, h'⟩

/-- Almost every point of the sector lies on the segment from the origin to a support point. -/
theorem ae_sector (a b : ℝ) : ∀ᵐ y : Plane, y ∈ sector K a b → ∃ t ∈ Icc a b, ∃ s ∈ Ioc (0 : ℝ) 1,
    y = s • pt K t ∧ dens p q K y = wt p q K t := by
  have B := S.between
  filter_upwards [B.ae_smooth] with y hy hys
  obtain ⟨hyK, t, ht, hte⟩ := hys
  have hn := B.nrm_spec hy.2
  rw [← hte] at hn
  have e := S.eq_pt (B.frontier_subset hy.2.1) hn
  have hg := B.gauge_pos hy.1
  refine ⟨t, ht, gauge K y, ⟨hg, B.gauge_le_one_iff.2 hyK⟩, ?_, ?_⟩
  · rw [← e, rad, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  · rw [dens, ← hte, e, S.inner_pt, wt]

theorem sector_upper {a b : ℝ} (hX : ∀ t ∈ Icc a b, 0 < cX K a t)
    (hm : ∀ t ∈ Icc a b, cY K a a / cX K a a ≤ cY K a t / cX K a t ∧
      cY K a t / cX K a t ≤ cY K a b / cX K a b) :
    volume (sector K a b) ≤ ENNReal.ofReal (supp K (dir a) / 2) *
      ENNReal.ofReal (supp K (dir a) * (cY K a b / cX K a b - cY K a a / cX K a a)) := by
  set c := supp K (dir a) with hc
  have hc0 : 0 < c := S.supp_pos a
  have h := volume_model (measurableSet_Icc (a := c * (cY K a a / cX K a a))
    (b := c * (cY K a b / cX K a b))) hc0 a
  rw [Real.volume_Icc, ← mul_sub] at h
  rw [← h]
  refine measure_mono_ae ?_
  filter_upwards [S.ae_sector a b] with y hy hys
  obtain ⟨t, ht, s, hs, rfl, -⟩ := hy hys
  have hXt := hX t ht
  have hle : cX K a t ≤ c := S.cX_le a t
  refine ⟨(c * (cY K a t / cX K a t), s * cX K a t / c),
    ⟨⟨mul_le_mul_of_nonneg_left (hm t ht).1 hc0.le, mul_le_mul_of_nonneg_left (hm t ht).2 hc0.le⟩,
      div_pos (mul_pos hs.1 hXt) hc0, ?_⟩, ?_⟩
  · rw [div_le_one hc0]
    calc s * cX K a t ≤ 1 * c := mul_le_mul hs.2 hle hXt.le zero_le_one
      _ = c := one_mul c
  · simp only
    rw [pt_eq_fr a t, smul_fr]
    congr 1
    ext <;> simp only <;> field_simp

theorem sector_lower {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m) (hX : ∀ t ∈ Icc a b, m ≤ cX K a t) :
    ENNReal.ofReal (m / 2) * ENNReal.ofReal (m * (cY K a b / cX K a b - cY K a a / cX K a a)) ≤
      volume (sector K a b) := by
  have B := S.between
  have h := volume_model (measurableSet_Ioo (a := m * (cY K a a / cX K a a))
    (b := m * (cY K a b / cX K a b))) hm a
  rw [Real.volume_Ioo, ← mul_sub] at h
  rw [← h]
  refine measure_mono_ae ?_
  filter_upwards [B.ae_smooth] with y hy hyM
  obtain ⟨⟨v, z⟩, ⟨hv, hz⟩, rfl⟩ := hyM
  simp only at hv hz hy ⊢
  have hcont : ContinuousOn (fun t => m * (cY K a t / cX K a t)) (Icc a b) :=
    continuousOn_const.mul ((S.continuous_cY a).continuousOn.div (S.continuous_cX a).continuousOn
      fun t ht => (hm.trans_le (hX t ht)).ne')
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hab hcont ⟨hv.1.le, hv.2.le⟩
  simp only at hte
  have hXt := hm.trans_le (hX t ht)
  have e : fr a (z * m, z * v) = (z * m / cX K a t) • pt K t := by
    rw [pt_eq_fr a t, smul_fr, ← hte]
    congr 1
    ext <;> simp only <;> field_simp
  have hs0 : 0 < z * m / cX K a t := div_pos (mul_pos hz.1 hm) hXt
  have hs1 : z * m / cX K a t ≤ 1 := by
    rw [div_le_one hXt]
    calc z * m ≤ 1 * cX K a t := mul_le_mul hz.2 (hX t ht) hm.le zero_le_one
      _ = _ := one_mul _
  obtain ⟨hg, hr⟩ := B.rad_smul (S.pt_mem_frontier t) hs0
  change fr a (z * m, z * v) ∈ sector K a b
  rw [e] at hy ⊢
  rw [hr] at hy
  refine ⟨B.gauge_le_one_iff.1 (hg.le.trans hs1), t, ht, ?_⟩
  rw [hr, S.nrm_eq hy.2 (S.pt_spec t).2]

theorem mass_lower {a b w₁ g₂ : ℝ} (hab : a ≤ b) (hb : b < a + 2 * π)
    (hw : ∀ t ∈ Icc a b, w₁ ≤ wt p q K t) (hg : ∀ t ∈ Icc a b, g t ≤ g₂) :
    ENNReal.ofReal w₁ * volume (sector K a b) ≤ ENNReal.ofReal g₂ * ENNReal.ofReal (b - a) := by
  calc _ = ∫⁻ _ in sector K a b, ENNReal.ofReal w₁ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in sector K a b, ENNReal.ofReal (dens p q K y) := by
        refine setLIntegral_mono_ae' (S.measurableSet_sector a b) ?_
        filter_upwards [S.ae_sector a b] with y hy hys
        obtain ⟨t, ht, _, _, _, h⟩ := hy hys
        rw [h]; exact ENNReal.ofReal_le_ofReal (hw t ht)
    _ = ∫⁻ θ in Icc a b, ENNReal.ofReal (g θ) := S.lintegral_sector hab hb
    _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal g₂ :=
        setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hg t ht)
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc]

theorem mass_upper {a b w₂ g₁ : ℝ} (hab : a ≤ b) (hb : b < a + 2 * π)
    (hw : ∀ t ∈ Icc a b, wt p q K t ≤ w₂) (hg : ∀ t ∈ Icc a b, g₁ ≤ g t) :
    ENNReal.ofReal g₁ * ENNReal.ofReal (b - a) ≤ ENNReal.ofReal w₂ * volume (sector K a b) := by
  calc _ = ∫⁻ _ in Icc a b, ENNReal.ofReal g₁ := by rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ ∫⁻ θ in Icc a b, ENNReal.ofReal (g θ) :=
        setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hg t ht)
    _ = ∫⁻ y in sector K a b, ENNReal.ofReal (dens p q K y) := (S.lintegral_sector hab hb).symm
    _ ≤ ∫⁻ _ in sector K a b, ENNReal.ofReal w₂ := by
        refine setLIntegral_mono_ae' (S.measurableSet_sector a b) ?_
        filter_upwards [S.ae_sector a b] with y hy hys
        obtain ⟨t, ht, _, _, _, h⟩ := hy hys
        rw [h]; exact ENNReal.ofReal_le_ofReal (hw t ht)
    _ = _ := by rw [setLIntegral_const]

end CircleSolution
end PlanarPacking
