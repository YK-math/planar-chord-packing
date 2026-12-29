module
public import Mathlib
@[expose] public section

/-!
# Brouwer's fixed point theorem

The proof is the volume argument of Milnor and Rogers: a `C¹` retraction of the ball onto the sphere
would make the volume of the ball equal to the integral of a vanishing Jacobian determinant.
-/
namespace PlanarPacking
open MeasureTheory Set Metric Filter Topology Module
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

section Retraction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `det (1 + A)` is a fixed affine combination of the numbers `det (1 + t A)` for small `t`. -/
theorem exists_det_interpolation {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℝ, ∃ t : ℕ → ℝ, (∀ i, 0 < t i ∧ t i < ε) ∧
      ∑ i ∈ Finset.range (finrank ℝ E + 1), c i = 1 ∧
      ∀ A : E →L[ℝ] E, (ContinuousLinearMap.id ℝ E + A).det =
        ∑ i ∈ Finset.range (finrank ℝ E + 1), c i * (ContinuousLinearMap.id ℝ E + t i • A).det := by
  classical
  set n := finrank ℝ E
  let t : ℕ → ℝ := fun i => ε / (i + 2)
  have ht : Set.InjOn t (Finset.range (n + 1)) := by
    intro i _ j _ h
    have h' : ε / ((i : ℝ) + 2) = ε / ((j : ℝ) + 2) := h
    have hi : (0 : ℝ) < i + 2 := by positivity
    have hj : (0 : ℝ) < j + 2 := by positivity
    rw [div_eq_div_iff hi.ne' hj.ne'] at h'
    have := mul_left_cancel₀ hε.ne' h'
    exact_mod_cast (by linarith : (i : ℝ) = j)
  refine ⟨fun i => (Lagrange.basis (Finset.range (n + 1)) t i).eval 1, t, fun i => ⟨by positivity, ?_⟩,
    ?_, fun A => ?_⟩
  · exact div_lt_self hε (by have : (0 : ℝ) ≤ i := by positivity
                             linarith)
  · have := congrArg (Polynomial.eval 1) (Lagrange.sum_basis ht (by simp))
    simpa [Polynomial.eval_finsetSum] using this
  · let b := stdOrthonormalBasis ℝ E
    let M := LinearMap.toMatrix b.toBasis b.toBasis (A : E →ₗ[ℝ] E)
    let P : Polynomial ℝ := Matrix.det ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C +
      (1 : Matrix _ _ ℝ).map Polynomial.C)
    have hP : ∀ s : ℝ, P.eval s = (ContinuousLinearMap.id ℝ E + s • A).det := by
      intro s
      have e1 : (ContinuousLinearMap.id ℝ E + s • A).det
          = Matrix.det (LinearMap.toMatrix b.toBasis b.toBasis
            ((ContinuousLinearMap.id ℝ E + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
        rw [LinearMap.det_toMatrix]
      rw [e1]
      have e2 : LinearMap.toMatrix b.toBasis b.toBasis
          ((ContinuousLinearMap.id ℝ E + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = s • M + 1 := by
        rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
          map_smul, add_comm]
        congr 1
        exact LinearMap.toMatrix_id _
      rw [e2]
      simp only [P]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [Matrix.map_apply, hij] <;> ring
    have hd : P.degree < (Finset.range (n + 1)).card := by
      have h1 := Polynomial.natDegree_det_X_add_C_le M (1 : Matrix _ _ ℝ)
      rw [Fintype.card_fin] at h1
      rw [Finset.card_range]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact_mod_cast Nat.lt_succ_of_le h1
    have h2 := congrArg (Polynomial.eval 1) (Lagrange.eq_interpolate ht hd)
    rw [hP, one_smul, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP, mul_comm]

theorem det_one_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + A).det := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (ContinuousLinearMap.id ℝ E + s • A).det ≠ 0 := by
    intro s hs h0
    have h1 : LinearMap.det ((ContinuousLinearMap.id ℝ E + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := h0
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h1).ne'
    have h2 : v + s • A v = 0 := by simpa using hv
    have h3 : ‖v‖ = s * ‖A v‖ := by
      rw [eq_neg_of_add_eq_zero_left h2, norm_neg, norm_smul, Real.norm_of_nonneg hs.1,
        ← eq_neg_of_add_eq_zero_left h2]
    have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have h5 := A.le_opNorm v
    nlinarith [hs.1, hs.2, norm_nonneg (A v), mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (A v))]
  have hc : ContinuousOn (fun s : ℝ => (ContinuousLinearMap.id ℝ E + s • A).det) (Icc 0 1) := by
    refine (ContinuousLinearMap.continuous_det.comp ?_).continuousOn
    fun_prop
  by_contra hneg
  have h1 : (ContinuousLinearMap.id ℝ E + (1 : ℝ) • A).det ≤ 0 := by simpa using hneg
  have h0 : (0 : ℝ) ≤ (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det := by
    simp [ContinuousLinearMap.det]
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc' zero_le_one hc ⟨h1, h0⟩
  exact hne s hs h

variable [MeasurableSpace E] [BorelSpace E]

theorem no_retraction [Nontrivial E] {U : Set E} (hU : IsOpen U) (hB : closedBall (0 : E) 1 ⊆ U)
    {r : E → E} (hr : ContDiffOn ℝ 1 r U) (h1 : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1)
    (hs : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  set B := closedBall (0 : E) 1
  have hBc : IsCompact B := isCompact_closedBall 0 1
  let g : E → E := fun x => r x - x
  have hrd : ∀ x ∈ U, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  let D : E → E →L[ℝ] E := fun x => fderiv ℝ r x - ContinuousLinearMap.id ℝ E
  have hgd : ∀ x ∈ U, HasFDerivAt g (D x) x := fun x hx => (hrd x hx).sub (hasFDerivAt_id x)
  have hDc : ContinuousOn D B :=
    ((hr.continuousOn_fderiv_of_isOpen hU le_rfl).mono hB).sub continuousOn_const
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hDc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [B]))
  have hgl : ∀ x ∈ B, ∀ y ∈ B, ‖g x - g y‖ ≤ C * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hgd z (hB hz)).hasFDerivWithinAt) hC hy hx
  have hgs : ∀ x, ‖x‖ = 1 → g x = 0 := fun x hx => by simp [g, hs x hx]
  classical
  let G : E → E := fun x => if ‖x‖ ≤ 1 then g x else 0
  have key : ∀ x y : E, ‖x‖ ≤ 1 → 1 < ‖y‖ → ‖g x‖ ≤ 2 * C * ‖x - y‖ := by
    intro x y hx hy
    have hy0 : 0 < ‖y‖ := by linarith
    have hz : ‖(‖y‖⁻¹ • y)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    have h2 := hgl x (by simpa [B] using hx) (‖y‖⁻¹ • y) (by simp [B, hz])
    rw [hgs _ hz, sub_zero] at h2
    have h3 : ‖y - ‖y‖⁻¹ • y‖ = ‖y‖ - 1 := by
      have : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by
        rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hy.le)]
      field_simp
    have h4 : ‖x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ + ‖y - ‖y‖⁻¹ • y‖ := norm_sub_le_norm_sub_add_norm_sub ..
    have h5 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
    have h6 : ‖x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by linarith
    calc ‖g x‖ ≤ C * ‖x - ‖y‖⁻¹ • y‖ := h2
      _ ≤ C * (2 * ‖x - y‖) := by gcongr
      _ = _ := by ring
  have hG : ∀ x y, ‖G x - G y‖ ≤ 2 * C * ‖x - y‖ := by
    intro x y
    simp only [G]
    split_ifs with hx hy hy
    · refine (hgl x (by simpa [B] using hx) y (by simpa [B] using hy)).trans ?_
      nlinarith [mul_nonneg hC0 (norm_nonneg (x - y))]
    · simpa using key x y hx (not_le.1 hy)
    · rw [zero_sub, norm_neg, norm_sub_rev x y]; exact key y x hy (not_le.1 hx)
    · simp only [sub_self, norm_zero]; positivity
  set ε : ℝ := min 1 (1 / (2 * C + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  -- the volume identity for small `t`
  have hvol : ∀ t : ℝ, 0 < t → t < ε →
      ∫ x in B, (ContinuousLinearMap.id ℝ E + t • D x).det = (volume : Measure E).real B := by
    intro t ht0 htε
    have ht1 : t < 1 := htε.trans_le (min_le_left _ _)
    have htC : t * (2 * C) < 1 := by
      have := htε.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith
    let F : E → E := fun x => x + t • g x
    have hF : ∀ x ∈ B, HasFDerivWithinAt F (ContinuousLinearMap.id ℝ E + t • D x) B x := fun x hx =>
      ((hasFDerivAt_id x).add ((hgd x (hB hx)).const_smul t)).hasFDerivWithinAt
    have hinj : InjOn F B := by
      intro x hx y hy hxy
      have h2 : x - y = t • (g y - g x) := by
        have : x + t • g x = y + t • g y := hxy
        rw [smul_sub]; rw [← sub_eq_zero] at this ⊢; rw [← this]; abel
      have h3 : ‖x - y‖ ≤ t * (C * ‖x - y‖) := by
        conv_lhs => rw [h2, norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
        gcongr; exact hgl x hx y hy
      by_contra hne
      have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      nlinarith [mul_nonneg ht0.le hC0]
    have himg : F '' B = B := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        have : F x = (1 - t) • x + t • r x := by simp only [F, g, smul_sub, sub_smul, one_smul]; abel
        rw [this]
        refine (convex_closedBall (0 : E) 1) hx ?_ (by linarith) ht0.le (by ring)
        simp [h1 x hx]
      · intro y hy
        obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0, (κ : ℝ) = t * (2 * C) := ⟨⟨t * (2 * C), by positivity⟩, rfl⟩
        have hK : LipschitzWith κ fun x => y - t • G x := by
          refine LipschitzWith.of_dist_le_mul fun a b => ?_
          rw [dist_eq_norm, dist_eq_norm]
          have : y - t • G a - (y - t • G b) = t • (G b - G a) := by rw [smul_sub]; abel
          rw [this, norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
          calc t * ‖G a - G b‖ ≤ t * (2 * C * ‖a - b‖) := by gcongr; exact hG a b
            _ = _ := by rw [hκ]; ring
        have hct : ContractingWith κ fun x => y - t • G x :=
          ⟨by rw [← NNReal.coe_lt_coe, hκ]; exact_mod_cast htC, hK⟩
        have hfix := hct.fixedPoint_isFixedPt
        set x := ContractingWith.fixedPoint (fun x => y - t • G x) hct
        have hx : y - t • G x = x := hfix
        by_cases hxB : ‖x‖ ≤ 1
        · refine ⟨x, by simpa [B] using hxB, ?_⟩
          simp only [G, ite_eq_left hxB] at hx
          simp only [F]; nth_rewrite 1 [← hx]; abel
        · simp only [G, ite_eq_right hxB, smul_zero, sub_zero] at hx
          rw [hx] at hy
          exact absurd (by simpa [B] using hy) hxB
    have h2 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
      hBc.measurableSet hF hinj (fun _ => (1 : ℝ))
    rw [himg] at h2
    simp only [smul_eq_mul, mul_one, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      univ_inter] at h2
    rw [h2]
    refine setIntegral_congr_fun hBc.measurableSet fun x hx => ?_
    refine (abs_of_pos (det_one_add_pos ?_)).symm
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖D x‖ ≤ t * C := by gcongr; exact hC x hx
      _ < 1 := by nlinarith [mul_nonneg ht0.le hC0]
  obtain ⟨c, t, ht, hc1, hdet⟩ := exists_det_interpolation (E := E) hε
  have hint : ∀ s : ℝ, IntegrableOn (fun x => (ContinuousLinearMap.id ℝ E + s • D x).det) B := by
    intro s
    refine ContinuousOn.integrableOn_compact hBc ?_
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add (hDc.const_smul s))
  have hfin : ∫ x in B, (ContinuousLinearMap.id ℝ E + D x).det = (volume : Measure E).real B := by
    rw [setIntegral_congr_fun hBc.measurableSet fun x _ => hdet (D x)]
    rw [integral_finsetSum _ fun i _ => (hint (t i)).const_mul (c i)]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ => by rw [hvol (t i) (ht i).1 (ht i).2], ← Finset.sum_mul, hc1,
      one_mul]
  have hzero : ∫ x in B, (ContinuousLinearMap.id ℝ E + D x).det = 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure E), x ∉ sphere (0 : E) 1 :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero)
    rw [setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hBc.measurableSet, integral_zero]
    filter_upwards [hae] with x hx hxB
    have hxb : x ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (by simpa [B] using hxB) (by simpa using hx)
    have e : ContinuousLinearMap.id ℝ E + D x = fderiv ℝ r x := by simp [D]
    rw [e]
    have hconst : ∀ v, ⟪r x, fderiv ℝ r x v⟫ = 0 := by
      intro v
      have h2 : HasFDerivAt (fun y => ⟪r y, r y⟫) _ x := (hrd x (hB hxB)).inner ℝ (hrd x (hB hxB))
      have h3 : HasFDerivAt (fun y => ⟪r y, r y⟫) (0 : E →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
        rw [real_inner_self_eq_norm_sq, h1 y (ball_subset_closedBall hy), one_pow]
      have h4 := congrArg (fun L : E →L[ℝ] ℝ => L v) (h2.unique h3)
      simp [fderivInnerCLM_apply] at h4
      rw [real_inner_comm (r x)] at h4
      linarith
    by_contra hne
    have hu : IsUnit (LinearMap.det ((fderiv ℝ r x : E →L[ℝ] E) : E →ₗ[ℝ] E)) :=
      isUnit_iff_ne_zero.2 hne
    have hsurj := (LinearMap.range_eq_top.1 ((LinearMap.isUnit_iff_range_eq_top _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 hu)))
    obtain ⟨v, hv⟩ := hsurj (r x)
    have h5 := hconst v
    have hv' : fderiv ℝ r x v = r x := hv
    rw [hv', real_inner_self_eq_norm_sq, h1 x hxB] at h5
    norm_num at h5
  rw [hzero] at hfin
  have : 0 < (volume : Measure E).real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
  linarith

theorem brouwer_smooth [Nontrivial E] {f : E → E} (hf : ContDiff ℝ 1 f)
    (hB : ∀ x ∈ closedBall (0 : E) 1, f x ∈ closedBall (0 : E) 1) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hno
  push Not at hno
  let u : E → E := fun x => x - f x
  let d : E → ℝ := fun x => ⟪x, u x⟫ ^ 2 + ‖u x‖ ^ 2 * (1 - ‖x‖ ^ 2)
  let l : E → ℝ := fun x => (-⟪x, u x⟫ + √(d x)) / ‖u x‖ ^ 2
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hf
  have hd : ContDiff ℝ 1 d :=
    ((contDiff_id.inner ℝ hu).pow 2).add ((hu.norm_sq ℝ).mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  let U : Set E := {x | u x ≠ 0} ∩ {x | 0 < d x}
  have hU : IsOpen U :=
    (isOpen_ne_fun hu.continuous continuous_const).inter (isOpen_lt continuous_const hd.continuous)
  have hin : ∀ x, ‖x‖ = 1 → 0 < ⟪x, u x⟫ := by
    intro x hx
    have hxB : x ∈ closedBall (0 : E) 1 := by simp [hx]
    have h2 : ‖f x‖ ≤ 1 := by simpa using hB x hxB
    have h3 : 0 < ‖x - f x‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hno x hxB).symm)
      positivity
    rw [norm_sub_sq_real, hx] at h3
    simp only [u, inner_sub_right, real_inner_self_eq_norm_sq, hx]
    nlinarith [norm_nonneg (f x)]
  have hBU : closedBall (0 : E) 1 ⊆ U := by
    intro x hx
    have h0 : u x ≠ 0 := sub_ne_zero.2 (hno x hx).symm
    refine ⟨h0, ?_⟩
    have h2 : ‖x‖ ≤ 1 := by simpa using hx
    have h3 : 0 < ‖u x‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
    rcases h2.lt_or_eq with h | h
    · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      simp only [mem_ofPred_eq, d]; positivity
    · have := hin x h
      simp only [mem_ofPred_eq, d, h]; norm_num; positivity
  refine no_retraction hU hBU (r := fun x => x + l x • u x) ?_ ?_ ?_
  · refine contDiff_id.contDiffOn.add (ContDiffOn.smul ?_ hu.contDiffOn)
    refine ContDiffOn.div ?_ (hu.norm_sq ℝ).contDiffOn fun x hx => ?_
    · exact ((contDiff_id.inner ℝ hu).neg.contDiffOn).add
        (hd.contDiffOn.sqrt fun x hx => (hx.2 : 0 < d x).ne')
    · exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx.1)
  · intro x hx
    have hxU := hBU hx
    have h0 : 0 < ‖u x‖ ^ 2 := by have := norm_pos_iff.2 hxU.1; positivity
    have h2 : ‖x + l x • u x‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
      have hl : l x * ‖u x‖ ^ 2 = -⟪x, u x⟫ + √(d x) := div_mul_cancel₀ _ h0.ne'
      have hsq : √(d x) ^ 2 = d x := Real.sq_sqrt (hxU.2 : 0 < d x).le
      have hdx : d x = ⟪x, u x⟫ ^ 2 + ‖u x‖ ^ 2 * (1 - ‖x‖ ^ 2) := rfl
      have h3 : (l x * ‖u x‖ ^ 2 + ⟪x, u x⟫) ^ 2 = d x := by rw [hl, neg_add_cancel_comm, hsq]
      have h4 : ‖u x‖ ^ 2 * (‖x‖ ^ 2 + 2 * (l x * ⟪x, u x⟫) + l x ^ 2 * ‖u x‖ ^ 2 - 1) = 0 := by
        rw [hdx] at h3; linear_combination h3
      have := (mul_eq_zero.1 h4).resolve_left h0.ne'
      linarith
    have h5 : 0 ≤ ‖x + l x • u x‖ := norm_nonneg _
    nlinarith
  · intro x hx
    have h2 := hin x hx
    have h3 : l x = 0 := by
      simp only [l, d, hx]
      norm_num
      rw [Real.sqrt_sq h2.le]; simp
    simp [h3]

theorem brouwer_ball [Nontrivial E] {f : E → E} (hf : Continuous f)
    (hB : ∀ x, f x ∈ closedBall (0 : E) 1) : ∃ x, f x = x := by
  by_contra hno
  push Not at hno
  have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  obtain ⟨x₀, _, hx₀⟩ := hBc.exists_isMinOn ⟨0, by simp⟩
    (f := fun x => ‖f x - x‖) (by fun_prop)
  set δ := ‖f x₀ - x₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀))
  set e := δ / 4
  have he : 0 < e := by positivity
  obtain ⟨g, hg, hgf⟩ : ∃ g : E → E, ContDiff ℝ 1 g ∧ ∀ x ∈ closedBall (0 : E) 1, ‖g x - f x‖ < e := by
    obtain ⟨g, hg, h2, -⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => e) continuous_const
      (fun _ => he)
    exact ⟨g, hg, fun x _ => by simpa [dist_eq_norm] using h2 x⟩
  have hfn : ∀ x, ‖f x‖ ≤ 1 := fun x => by simpa using hB x
  have h1e : 0 < 1 + e := by positivity
  have hgn : ∀ x ∈ closedBall (0 : E) 1, ‖g x‖ ≤ 1 + e := by
    intro x hx
    have h2 : ‖g x‖ ≤ ‖g x - f x‖ + ‖f x‖ := by simpa using norm_add_le (g x - f x) (f x)
    linarith [hgf x hx, hfn x]
  obtain ⟨x, hx, hfix⟩ := brouwer_smooth (f := fun x => (1 + e)⁻¹ • g x) (hg.const_smul _) (by
    intro x hx
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1e.le,
      inv_mul_le_iff₀ h1e, mul_one]
    exact hgn x hx)
  have h2 : g x = (1 + e) • x := by
    conv_rhs => rw [← hfix]
    rw [smul_smul, mul_inv_cancel₀ h1e.ne', one_smul]
  have h3 : f x - x = -(g x - f x) + e • x := by rw [h2, add_smul, one_smul]; abel
  have h4 : ‖f x - x‖ ≤ e + e * 1 := by
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg he.le]
    have : ‖x‖ ≤ 1 := by simpa using hx
    gcongr
    exact (hgf x hx).le
  have h5 : δ ≤ ‖f x - x‖ := hx₀ hx
  have : e = δ / 4 := rfl
  linarith

end Retraction

/-- Brouwer's theorem for a retract of Euclidean space with bounded image. -/
theorem brouwer_retract {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : Bornology.IsBounded S)
    {ρ : (ι → ℝ) → (ι → ℝ)} (hρ : Continuous ρ) (hρS : ∀ x, ρ x ∈ S) (hρid : ∀ x ∈ S, ρ x = x)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContinuousOn f S) (hfS : ∀ x ∈ S, f x ∈ S) :
    ∃ x ∈ S, f x = x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨ρ 0, hρS 0, Subsingleton.elim _ _⟩
  let L : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, ∀ x ∈ S, ‖L.symm x‖ ≤ R := by
    obtain ⟨R, hR⟩ := ((L.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).lipschitzWith.isBounded_image hS).exists_norm_le
    exact ⟨max R 1, by positivity, fun x hx => (hR _ (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  have hc : Continuous fun x => f (ρ x) := hf.comp_continuous hρ hρS
  obtain ⟨z, hz⟩ := brouwer_ball (E := EuclideanSpace ℝ ι)
    (f := fun z => R⁻¹ • L.symm (f (ρ (L (R • z))))) (by
      have := hc.comp (L.continuous.comp (continuous_const_smul R))
      exact (continuous_const_smul R⁻¹).comp (L.symm.continuous.comp this)) (by
      intro z
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
        inv_mul_le_iff₀ hR0, mul_one]
      exact hR _ (hfS _ (hρS _)))
  have h2 : f (ρ (L (R • z))) = L (R • z) := by
    have := congrArg (fun y => L (R • y)) hz
    simpa [smul_smul, mul_inv_cancel₀ hR0.ne'] using this
  have h3 : L (R • z) ∈ S := h2 ▸ hfS _ (hρS _)
  exact ⟨_, h3, by rwa [hρid _ h3] at h2⟩

/-- Brouwer's theorem on a closed coordinate box. -/
theorem brouwer_box {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : a ≤ b)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContinuousOn f (Icc a b)) (hfS : ∀ x ∈ Icc a b, f x ∈ Icc a b) :
    ∃ x ∈ Icc a b, f x = x := by
  refine brouwer_retract (isCompact_Icc.isBounded) (ρ := fun x => a ⊔ (x ⊓ b)) ?_ ?_ ?_ hf hfS
  · refine continuous_pi fun i => ?_
    simp only [Pi.sup_apply, Pi.inf_apply]
    fun_prop
  · exact fun x => ⟨le_sup_left, sup_le hab inf_le_right⟩
  · intro x hx
    simp [inf_eq_left.2 hx.2, sup_eq_right.2 hx.1]

end PlanarPacking
