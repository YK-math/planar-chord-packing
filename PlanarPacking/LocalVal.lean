module
public import PlanarPacking.LocalInt

/-!
# Closed forms of the limiting masses
-/
@[expose] public section
namespace PlanarPacking
open Real MeasureTheory Filter Topology

/-- `Ψ z = ∫_{-1}^{1} e^{z x} dx`. -/
noncomputable def Psi (z : ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, exp (z * x)

/-- Limiting mass factor of an outer edge. -/
noncomputable def Lr (a s t : ℝ) : ℝ := 2 / (a - s) * exp (-((a - s) * t) / (2 * a))

/-- Limiting mass factor of the central edge. -/
noncomputable def Lc (a s t : ℝ) : ℝ := exp (-t / 2) * (t / a) * Psi (s * t / (2 * a))

/-- The common factor. -/
noncomputable def Zfac (a s t : ℝ) : ℝ := 2 * (Lr a (-s) t + Lc a s t + Lr a s t)

theorem Psi_zero : Psi 0 = 2 := by simp [Psi]; norm_num

theorem hasDerivAt_Psi : HasDerivAt Psi 0 0 := by
  have hb : ∀ z : ℝ, |z| ≤ 1 → |Psi z - 2| ≤ 2 * z ^ 2 := by
    intro z hz
    have e : Psi z - 2 = ∫ x in (-1 : ℝ)..1, (exp (z * x) - 1 - z * x) := by
      have i1 : IntervalIntegrable (fun x => exp (z * x)) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have i2 : IntervalIntegrable (fun x => z * x) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_sub (i1.sub intervalIntegrable_const) i2,
        intervalIntegral.integral_sub i1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id]
      simp [Psi]; norm_num
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := z ^ 2) (f := fun x => exp (z * x) - 1 - z * x) (fun x hx => by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have hx1 : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2⟩
        have h1 : |z * x| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hz (abs_nonneg _) hx1
        refine (abs_exp_sub_one_sub_id_le h1).trans ?_
        rw [mul_pow, ← sq_abs x]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hx1))
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    norm_num; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
    have := hb h (by simpa using (mem_ball_zero_iff.1 hh).le)
    simpa [Psi_zero] using this
  · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

section Values
variable {a s t : ℝ} (ha : 0 < a) (hs : |s| < a) (ht : 0 ≤ t)
include ha hs

theorem right_value (T : ℝ) :
    ∫ ω in Set.Ioi T, exp (-(ω * (a - s)) / 2) = 2 / (a - s) * exp (-((a - s) * T) / 2) := by
  have h1 : 0 < a - s := by linarith [(abs_lt.1 hs).2]
  have h := integral_exp_mul_Ioi (a := -(a - s) / 2) (by linarith) T
  have e : ∀ ω : ℝ, exp (-(ω * (a - s)) / 2) = exp (-(a - s) / 2 * ω) := fun ω => by
    congr 1; ring
  simp_rw [e]
  rw [h]
  have e2 : -(a - s) / 2 * T = -((a - s) * T) / 2 := by ring
  rw [e2]
  field_simp

theorem integral_right :
    (∫ ω, (Set.Ioi (t / a)).indicator (fun ω => exp (-(ω * (a - s)) / 2)) ω) = Lr a s t := by
  rw [integral_indicator measurableSet_Ioi, right_value ha hs, Lr]
  congr 2
  field_simp

omit hs in
include ht in
theorem integral_central :
    (∫ ω, (Set.Ioo (-(t / a)) (t / a)).indicator (fun ω => exp (-(t + ω * (-s)) / 2)) ω) =
      Lc a s t := by
  have h0 : 0 ≤ t / a := by positivity
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), Lc, Psi]
  have e : ∀ ω : ℝ, exp (-(t + ω * (-s)) / 2) = exp (-t / 2) * exp (s / 2 * ω) := fun ω => by
    rw [← exp_add]; congr 1; ring
  rw [intervalIntegral.integral_congr (g := fun ω => exp (-t / 2) * exp (s / 2 * ω))
    (fun ω _ => e ω)]
  rw [intervalIntegral.integral_const_mul, mul_assoc]
  congr 1
  have h := intervalIntegral.mul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (f := fun ω => exp (s / 2 * ω)) (c := t / a)
  rw [mul_neg, mul_one] at h
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  change exp _ = exp _
  congr 1; field_simp

include ht in
theorem integrable_body :
    Integrable (Set.indicator {p : ℝ × ℝ | bdry a s t p.1 < p.2} fun p => exp (-p.2 / 2)) := by
  have hk : 0 < (a - |s|) / 4 := by linarith
  have hm : MeasurableSet {p : ℝ × ℝ | bdry a s t p.1 < p.2} :=
    measurableSet_lt ((continuous_bdry _ _ _).measurable.comp measurable_fst) measurable_snd
  refine Integrable.mono' ((integrable_exp_abs hk).mul_prod
    (integrable_exp_abs (k := 1 / 4) (by norm_num)))
    ((Measurable.indicator (by fun_prop) hm).aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ {p : ℝ × ℝ | bdry a s t p.1 < p.2}
  · rw [Set.indicator_of_mem hp, norm_of_nonneg (exp_pos _).le, ← exp_add]
    refine exp_le_exp.2 ?_
    have h1 : bdry a s t p.1 < p.2 := hp
    have h2 : a * |p.1| - |s| * |p.1| ≤ bdry a s t p.1 := by
      unfold bdry
      have := le_max_left (a * |p.1|) t
      have h3 : s * p.1 ≤ |s| * |p.1| := by rw [← abs_mul]; exact le_abs_self _
      linarith
    have h4 : 0 ≤ (a - |s|) * |p.1| := mul_nonneg (by linarith) (abs_nonneg _)
    rw [abs_of_pos (by linarith : 0 < p.2)]
    linarith
  · rw [Set.indicator_of_notMem hp, norm_zero]; positivity

include ht in
theorem bodyInt_eq : bodyInt a s t = Zfac a s t := by
  have hT : 0 ≤ t / a := by positivity
  have hint := integrable_body ha hs ht
  have hs1 := abs_lt.1 hs
  have in1 : ∀ v : ℝ, (∫ u, Set.indicator {p : ℝ × ℝ | bdry a s t p.1 < p.2}
      (fun p => exp (-p.2 / 2)) (v, u)) = 2 * exp (-bdry a s t v / 2) := by
    intro v
    have e : (fun u => Set.indicator {p : ℝ × ℝ | bdry a s t p.1 < p.2}
        (fun p => exp (-p.2 / 2)) (v, u)) =
        (Set.Ioi (bdry a s t v)).indicator fun u => exp (-1 / 2 * u) := by
      funext u
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi]
      congr 1; congr 1; ring
    rw [e, integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by norm_num)]
    have e2 : -1 / 2 * bdry a s t v = -bdry a s t v / 2 := by ring
    rw [e2]; ring
  have hint2 : Integrable fun v => 2 * exp (-bdry a s t v / 2) := by
    have := hint.integral_prod_left
    simpa only [in1] using this
  rw [bodyInt, Measure.volume_eq_prod, integral_prod _ hint]
  simp_rw [in1]
  have k1 : ∫ v in Set.Ioi (t / a), 2 * exp (-bdry a s t v / 2) = 2 * Lr a s t := by
    rw [integral_const_mul]
    congr 1
    rw [← integral_right ha hs, integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv' : t / a < v := hv
    have h1 : t < v * a := (div_lt_iff₀ ha).1 hv'
    simp only [bdry]
    rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
    congr 1; ring
  have k2 : ∫ v in Set.Iic (-(t / a)), 2 * exp (-bdry a s t v / 2) = 2 * Lr a (-s) t := by
    rw [integral_const_mul]
    congr 1
    rw [← integral_right ha (by rwa [abs_neg]), integral_indicator measurableSet_Ioi]
    have h := integral_comp_neg_Ioi (t / a) (fun v => exp (-bdry a s t v / 2))
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv' : t / a < v := hv
    have h1 : t < v * a := (div_lt_iff₀ ha).1 hv'
    simp only [bdry, abs_neg]
    rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
    congr 1; ring
  have k3 : ∫ v in Set.Ioc (-(t / a)) (t / a), 2 * exp (-bdry a s t v / 2) = 2 * Lc a s t := by
    rw [integral_const_mul]
    congr 1
    rw [← integral_central ha ht, integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have h1 : v * a ≤ t := (le_div_iff₀ ha).1 hv.2
    have h2 : -v * a ≤ t := (le_div_iff₀ ha).1 (by linarith [hv.1])
    simp only [bdry]
    rw [max_eq_right]
    · congr 1; ring
    · rcases abs_cases v with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := -(t / a)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint2.integrableOn
      hint2.integrableOn, ← Set.Ioc_union_Ioi_eq_Ioi (a := -(t / a)) (b := t / a) (by linarith),
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint2.integrableOn
      hint2.integrableOn, k1, k2, k3, Zfac]
  ring

end Values
end PlanarPacking
