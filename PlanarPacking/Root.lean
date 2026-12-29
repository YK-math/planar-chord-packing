module
public import PlanarPacking.LocalVal

/-!
# The limiting system of a group and its regular zero

Coordinates of `x : Fin 3 → ℝ` are `(b, s, t)`.  For a group of two normals the third coordinate
is a dummy one: the middle equation is `t + 1 = 1`.
-/
@[expose] public section
namespace PlanarPacking
open Real Filter Topology

/-- Half-span of a group, in units of `Δ`. -/
noncomputable def halfSpan : Bool → ℝ
  | false => 1 / 2
  | true => 1

/-- The depth of the central cut (absent for two normals). -/
def cut : Bool → ℝ → ℝ
  | false, _ => 0
  | true, t => t

/-- The limiting system: masses of the left, central and right edges. -/
noncomputable def limitMass (κ : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let a := halfSpan κ
  let t := cut κ (x 2)
  ![exp (x 0) * (Lr a (-x 1) t * Zfac a (x 1) t),
    bif κ then exp (x 0) * (Lc a (x 1) t * Zfac a (x 1) t) else x 2 + 1,
    exp (x 0) * (Lr a (x 1) t * Zfac a (x 1) t)]

/-- The zero of the limiting system. -/
noncomputable def root : Bool → Fin 3 → ℝ
  | false => ![-log 64, 0, 0]
  | true => ![1 - log 24, 0, 1]

/-- The inverse of the linear part at the zero. -/
noncomputable def invLin : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  | false, y => ![(y 0 + y 2) / 2, (y 2 - y 0) / 4, y 1]
  | true, y => ![y 1 - (y 1 - (y 0 + y 2) / 2) / 3, (y 2 - y 0) / 3, y 1 - (y 0 + y 2) / 2]

theorem invLin_eq_zero {κ : Bool} {y : Fin 3 → ℝ} (h : invLin κ y = 0) : y = 0 := by
  cases κ
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [invLin] at h0 h1 h2
    ext i; fin_cases i <;> simp <;> linarith
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [invLin] at h0 h1 h2
    ext i; fin_cases i <;> simp <;> linarith

theorem continuous_invLin (κ : Bool) : Continuous (invLin κ) := by
  refine continuous_pi fun i => ?_
  cases κ <;> fin_cases i <;> simp [invLin] <;> fun_prop

theorem norm_invLin_sub_le (κ : Bool) {y z : Fin 3 → ℝ} {ε : ℝ} (h : ∀ i, |y i - z i| ≤ ε) :
    ∀ i, |invLin κ y i - invLin κ z i| ≤ 3 * ε := by
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  intro i
  rw [abs_le]
  cases κ <;> fin_cases i <;> simp [invLin] <;> constructor <;> linarith

abbrev pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem hasFDerivAt_pr (i : Fin 3) (x : Fin 3 → ℝ) : HasFDerivAt (fun y => y i) (pr i) x :=
  (pr i).hasFDerivAt

theorem hasFDerivAt_Lr {a : ℝ} (ha : 0 < a) {S T : (Fin 3 → ℝ) → ℝ}
    {S' T' : (Fin 3 → ℝ) →L[ℝ] ℝ} {x : Fin 3 → ℝ} (hS : HasFDerivAt S S' x)
    (hT : HasFDerivAt T T' x) (h0 : S x = 0) :
    HasFDerivAt (fun y => Lr a (S y) (T y))
      ((Lr a 0 (T x) * (1 / a + T x / (2 * a))) • S' - (Lr a 0 (T x) / 2) • T') x := by
  have h1 : HasFDerivAt (fun y => a - S y) (-S') x := hS.const_sub a
  have hne : a - S x ≠ 0 := by rw [h0]; simpa using ha.ne'
  have h2 := (hasDerivAt_inv hne).comp_hasFDerivAt x h1
  have h3 := (((h1.mul hT).const_mul (-(1 / (2 * a)))).exp)
  have h4 := (h2.const_mul 2).mul h3
  refine (h4.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext v
    simp [h0, Lr]
    have : -(a * T x) / (2 * a) = -(a⁻¹ * 2⁻¹ * (a * T x)) := by field_simp
    rw [this]
    field_simp
    ring
  · simp only [Lr, Pi.mul_apply, Function.comp_apply]
    congr 1
    congr 1
    ring

theorem hasFDerivAt_Lc {S T : (Fin 3 → ℝ) → ℝ}
    {S' T' : (Fin 3 → ℝ) →L[ℝ] ℝ} {x : Fin 3 → ℝ} (hS : HasFDerivAt S S' x)
    (hT : HasFDerivAt T T' x) (h0 : S x = 0) :
    HasFDerivAt (fun y => Lc 1 (S y) (T y))
      ((exp (-T x / 2) * (2 - T x)) • T') x := by
  have h1 := ((hT.const_mul (-(1 / 2))).exp).mul hT
  have h2 := (hS.mul hT).const_mul (1 / 2)
  have h5 : HasDerivAt Psi 0 ((1 / 2) * (S x * T x)) := by simpa [h0] using hasDerivAt_Psi
  have h3 := h5.comp_hasFDerivAt x h2
  have h4 := h1.mul h3
  refine (h4.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext v
    have e : -(2⁻¹ * T x) = -T x / 2 := by ring
    simp [h0, Psi_zero, e]
    ring
  · simp only [Lc, Pi.mul_apply, Function.comp_apply]
    congr 1
    · congr 1
      · congr 1; ring
      · ring
    · congr 1; ring

/-- Derivatives of the three limiting masses at the zero. -/
noncomputable def linPart : Bool → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ
  | false => ![pr 0 - (2 : ℝ) • pr 1, pr 2, pr 0 + (2 : ℝ) • pr 1]
  | true => ![pr 0 - (3 / 2 : ℝ) • pr 1 - (2 / 3 : ℝ) • pr 2, pr 0 + (1 / 3 : ℝ) • pr 2,
      pr 0 + (3 / 2 : ℝ) • pr 1 - (2 / 3 : ℝ) • pr 2]

theorem root_false_value : limitMass false (root false) = 1 := by
  have h : exp (-log 64) = 1 / 64 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  ext i
  fin_cases i <;> simp [limitMass, root, cut, halfSpan, Zfac, Lr, Lc, h] <;> norm_num

theorem exp_half_sq : exp (-1 / 2) * exp (-1 / 2) = exp (-1) := by
  rw [← exp_add]; norm_num

theorem exp_root_true : exp (1 - log 24) * exp (-1) = 1 / 24 := by
  rw [← exp_add, show 1 - log 24 + -1 = -log 24 by ring, exp_neg, exp_log (by norm_num)]
  norm_num

theorem Lr_one : Lr 1 0 1 = 2 * exp (-1 / 2) := by simp [Lr]

theorem Lc_one : Lc 1 0 1 = 2 * exp (-1 / 2) := by simp [Lc, Psi_zero, mul_comm]

theorem root_true_value : limitMass true (root true) = 1 := by
  have h1 := exp_half_sq
  have h2 := exp_root_true
  ext i
  fin_cases i <;> simp [limitMass, root, cut, halfSpan, Zfac, Lr_one, Lc_one] <;>
    linear_combination (24 * exp (1 - log 24)) * h1 + 24 * h2

theorem hasFDerivAt_limitMass_false (i : Fin 3) :
    HasFDerivAt (fun x => limitMass false x i) (linPart false i) (root false) := by
  have h : exp (-log 64) = 1 / 64 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have hL : Lr 2⁻¹ 0 0 = 4 := by simp [Lr]; norm_num
  have hc : ∀ s, Lc 2⁻¹ s 0 = 0 := fun s => by simp [Lc]
  have e0 := (hasFDerivAt_pr 0 (root false)).exp
  have e1 := hasFDerivAt_Lr (a := 2⁻¹) (by norm_num) (hasFDerivAt_pr 1 (root false))
    (hasFDerivAt_const (0 : ℝ) (root false)) (by simp [root])
  have e2 := hasFDerivAt_Lr (a := 2⁻¹) (by norm_num) (hasFDerivAt_pr 1 (root false)).neg
    (hasFDerivAt_const (0 : ℝ) (root false)) (by simp [root])
  have eZ := (e2.add e1).const_mul 2
  fin_cases i
  · refine ((e0.mul (e2.mul eZ)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    · ext v; simp [linPart, root, h, hL]; ring
    · simp [limitMass, cut, halfSpan, Zfac, hc]
  · exact (hasFDerivAt_pr 2 (root false)).add_const 1
  · refine ((e0.mul (e1.mul eZ)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    · ext v; simp [linPart, root, h, hL]; ring
    · simp [limitMass, cut, halfSpan, Zfac, hc]

theorem hasFDerivAt_limitMass_true (i : Fin 3) :
    HasFDerivAt (fun x => limitMass true x i) (linPart true i) (root true) := by
  have h1 := exp_half_sq
  have h2 := exp_root_true
  have e0 := (hasFDerivAt_pr 0 (root true)).exp
  have e1 := hasFDerivAt_Lr (a := 1) (by norm_num) (hasFDerivAt_pr 1 (root true))
    (hasFDerivAt_pr 2 (root true)) (by simp [root])
  have e2 := hasFDerivAt_Lr (a := 1) (by norm_num) (hasFDerivAt_pr 1 (root true)).neg
    (hasFDerivAt_pr 2 (root true)) (by simp [root])
  have e3 := hasFDerivAt_Lc (hasFDerivAt_pr 1 (root true))
    (hasFDerivAt_pr 2 (root true)) (by simp [root])
  have eZ := ((e2.add e3).add e1).const_mul 2
  have h3 : exp (1 - log 24) * exp (-1 / 2) ^ 2 = 1 / 24 := by rw [sq, h1, h2]
  fin_cases i
  · refine ((e0.mul (e2.mul eZ)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    · ext v
      simp [linPart, root, Lr_one, Lc_one]
      linear_combination (24 * v 0 - 36 * v 1 - 16 * v 2) * h3
    · simp [limitMass, cut, halfSpan, Zfac]
  · refine ((e0.mul (e3.mul eZ)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    · ext v
      simp [linPart, root, Lr_one, Lc_one]
      linear_combination (24 * v 0 + 8 * v 2) * h3
    · simp [limitMass, cut, halfSpan, Zfac]
  · refine ((e0.mul (e1.mul eZ)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    · ext v
      simp [linPart, root, Lr_one, Lc_one]
      linear_combination (24 * v 0 + 36 * v 1 - 16 * v 2) * h3
    · simp [limitMass, cut, halfSpan, Zfac]

theorem root_value (κ : Bool) : limitMass κ (root κ) = 1 := by
  cases κ
  exacts [root_false_value, root_true_value]

theorem hasFDerivAt_limitMass (κ : Bool) (i : Fin 3) :
    HasFDerivAt (fun x => limitMass κ x i) (linPart κ i) (root κ) := by
  cases κ
  exacts [hasFDerivAt_limitMass_false i, hasFDerivAt_limitMass_true i]

/-- The corrected map has zero derivative at the zero of the system. -/
theorem hasFDerivAt_corrected (κ : Bool) (i : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ => x i - invLin κ (fun j => limitMass κ x j - 1) i)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (root κ) := by
  have d := fun j => (hasFDerivAt_limitMass κ j).sub_const 1
  have p := fun j => hasFDerivAt_pr j (root κ)
  cases κ
  · fin_cases i
    · refine ((p 0).sub (((d 0).add (d 2)).mul_const 2⁻¹)).congr_fderiv ?_
      ext v; simp [linPart]; ring
    · refine ((p 1).sub (((d 2).sub (d 0)).mul_const 4⁻¹)).congr_fderiv ?_
      ext v; simp [linPart]; ring
    · refine ((p 2).sub (d 1)).congr_fderiv ?_
      ext v; simp [linPart]
  · fin_cases i
    · refine ((p 0).sub ((d 1).sub (((d 1).sub (((d 0).add (d 2)).mul_const 2⁻¹)).mul_const
        3⁻¹))).congr_fderiv ?_
      ext v; simp [linPart]; ring
    · refine ((p 1).sub (((d 2).sub (d 0)).mul_const 3⁻¹)).congr_fderiv ?_
      ext v; simp [linPart]; ring
    · refine ((p 2).sub ((d 1).sub (((d 0).add (d 2)).mul_const 2⁻¹))).congr_fderiv ?_
      ext v; simp [linPart]; ring

/-- A small box around the zero is mapped to itself by the corrected map, also after a small
perturbation of the masses. -/
theorem exists_box (κ : Bool) {ρ : ℝ} (hρ : 0 < ρ) : ∃ r, 0 < r ∧ r ≤ ρ ∧ ∃ ε > 0,
    ∀ x y : Fin 3 → ℝ, (∀ i, |x i - root κ i| ≤ r) → (∀ i, |y i - limitMass κ x i| ≤ ε) →
      ∀ i, |x i - invLin κ (fun j => y j - 1) i - root κ i| ≤ r := by
  have hroot : invLin κ (fun j => limitMass κ (root κ) j - 1) = 0 := by
    have : (fun j => limitMass κ (root κ) j - 1) = 0 := by
      rw [root_value]; ext; simp
    rw [this]
    cases κ <;> ext i <;> fin_cases i <;> simp [invLin]
  have h1 : ∀ i, ∀ᶠ x in 𝓝 (root κ),
      |x i - invLin κ (fun j => limitMass κ x j - 1) i - root κ i| ≤ 1 / 2 * ‖x - root κ‖ := by
    intro i
    have h := (hasFDerivAt_iff_isLittleO.1 (hasFDerivAt_corrected κ i)).def
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h] with x hx
    simpa [hroot] using hx
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h1)
  refine ⟨min ρ (r₀ / 2), by positivity, min_le_left _ _, min ρ (r₀ / 2) / 6, by positivity, ?_⟩
  set r := min ρ (r₀ / 2) with hr
  have hr0 : 0 < r := by positivity
  intro x y hx hy i
  have hn : ‖x - root κ‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0.le).2 hx
  have h2 := hball x (by
    rw [mem_ball_iff_norm]
    have := min_le_right ρ (r₀ / 2)
    linarith) i
  have h3 := norm_invLin_sub_le κ (y := fun j => y j - 1) (z := fun j => limitMass κ x j - 1)
    (ε := r / 6) (fun j => by simpa using hy j) i
  have e : x i - invLin κ (fun j => y j - 1) i - root κ i =
      (x i - invLin κ (fun j => limitMass κ x j - 1) i - root κ i) -
        (invLin κ (fun j => y j - 1) i - invLin κ (fun j => limitMass κ x j - 1) i) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

end PlanarPacking
