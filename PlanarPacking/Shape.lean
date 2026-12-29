module
public import PlanarPacking.Exist

/-!
# The solutions attached to the words: chord measure, symmetry, roundness and separation
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

theorem norm_smul_dir {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖ρ • dir θ‖ = ρ := by
  rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg hρ]

theorem toPl_polar (ρ θ : ℝ) : toPl (ρ * cos θ, ρ * sin θ) = ρ • dir θ := by
  ext i; fin_cases i <;> simp [toPl, dir]

theorem exists_toPl (y : Plane) : ∃ z : ℝ × ℝ, toPl z = y :=
  ⟨(y 0, y 1), by ext i; fin_cases i <;> simp [toPl]⟩

theorem norm_toPl_sq (y : ℝ × ℝ) : ‖toPl y‖ ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [toPl, Fin.sum_univ_two]

theorem dir_injOn {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 8 * m * Δ = π) :
    Function.Injective fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ) := by
  intro i j hij
  have h0 : cos ((i : ℕ) * Δ) = cos ((j : ℕ) * Δ) := by
    simpa [dir] using congrFun (congrArg (fun v : Plane => v.ofLp) hij) 0
  have h1 : sin ((i : ℕ) * Δ) = sin ((j : ℕ) * Δ) := by
    simpa [dir] using congrFun (congrArg (fun v : Plane => v.ofLp) hij) 1
  have h2 : cos ((i : ℕ) * Δ - (j : ℕ) * Δ) = 1 := by
    rw [cos_sub, h0, h1]; linarith [sin_sq_add_cos_sq ((j : ℕ) * Δ)]
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
  have hm' : (0 : ℝ) < 8 * m := by positivity
  have hΔ0 : Δ ≠ 0 := by rintro rfl; simp at hΔ; exact pi_ne_zero hΔ.symm
  have h3 : n * (16 * m) = ((i : ℕ) : ℤ) - (j : ℕ) := by
    have : ((n * (16 * m) : ℤ) : ℝ) * Δ = ((((i : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℝ) * Δ := by
      push_cast
      rw [sub_mul, ← hn, ← hΔ]; ring
    exact_mod_cast mul_right_cancel₀ hΔ0 this
  have hi := i.2
  have hj := j.2
  have b1 : n < 1 := by
    by_contra hcon
    push Not at hcon
    have : 1 * (16 * m : ℤ) ≤ n * (16 * m) := by gcongr
    omega
  have b2 : -1 < n := by
    by_contra hcon
    push Not at hcon
    have : n * (16 * m : ℤ) ≤ -1 * (16 * m) := by gcongr
    omega
  have b3 : n = 0 := by omega
  rw [b3] at h3
  ext; omega

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

/-- The chord measure of the polygon when all normalised masses are one. -/
theorem chordMeasure_eq (p : ℝ) (h : ∀ k i c, mass p β Δ W X k i c = 1) :
    chordMeasure p (β + 3) (bodyPl β Δ m W X) =
      ∑ j : Fin (16 * m), ENNReal.ofReal (massUnit β Δ) • dirac (dir (((j : ℕ) : ℝ) * Δ)) := by
  rw [bodyPl, chordMeasure_poly p (β + 3) (fun _ => norm_dir _) (dir_injOn S.hm S.hΔ)
    fun j => S.hval_pos _]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨k, i, c, hc⟩ := S.exists_mass p j
  rw [h, mul_one] at hc
  congr 1

theorem neg_mem {y : Plane} (hy : y ∈ bodyPl β Δ m W X) : -y ∈ bodyPl β Δ m W X := by
  obtain ⟨z, rfl⟩ := exists_toPl y
  have : -toPl z = toPl (-z) := by ext i; fin_cases i <;> simp [toPl]
  rw [this, S.mem_bodyPl]
  exact S.neg_mem_body (S.mem_bodyPl.1 hy)

theorem norm_le {y : Plane} (hy : y ∈ bodyPl β Δ m W X) : ‖y‖ ≤ 1 + B / β := by
  obtain ⟨z, rfl⟩ := exists_toPl y
  have h1 := S.body_norm (S.mem_bodyPl.1 hy)
  rw [← norm_toPl_sq] at h1
  have := div_nonneg (by linarith [S.hB] : 0 ≤ B) (S.adm 0 0).pos.le
  exact le_of_sq_le_sq h1 (by linarith)

theorem ball_subset : Metric.closedBall 0 (1 - 511 / 1000 * Δ ^ 2 - (B + 2) / β) ⊆
    bodyPl β Δ m W X := by
  intro y hy j
  rw [mem_closedBall_zero_iff] at hy
  have h1 := real_inner_le_norm y (dir (((j : ℕ) : ℝ) * Δ))
  rw [norm_dir, mul_one] at h1
  exact h1.trans (hy.trans (S.hval_lower _))

/-- The point close to the vertex of a group. -/
theorem apex_mem (k : ℤ) (i : Fin 3) :
    (1 + (X k i 0 - 3) / β) • dir ((ctr W k i + X k i 1) * Δ) ∈ bodyPl β Δ m W X := by
  have A := S.adm k i
  have hβ := A.pos
  have hpt : ((1 + (X k i 0 - 3) / β, 0) : ℝ × ℝ) ∈ frameBody β Δ W X k i := by
    have e : 1 + (X k i 0 - 3) / β = 1 + X k i 0 / β - 3 / β := by ring
    have h3 : 0 ≤ 1 / β := by positivity
    have h3' : 3 / β = 3 * (1 / β) := by ring
    have ang := A.angle
    have ang' := A.reflect.angle
    have small : ∀ z : ℝ, |z| ≤ 1 / 50 → 99 / 100 ≤ cos z := fun z hz => by
      have := one_sub_sq_div_two_le_cos (x := z)
      have h4 : z ^ 2 ≤ (1 / 50) ^ 2 := sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2
      linarith
    have hsΔ : |-X k i 1 * Δ| ≤ 1 / 50 := by
      rw [abs_mul, abs_neg, abs_of_pos S.Δpos]
      calc |X k i 1| * Δ ≤ 1 / 200 * (1 / 100) := by gcongr <;> first | exact S.hs k i | exact S.hΔ1 | exact S.Δpos.le
        _ ≤ _ := by norm_num
    refine S.frame_mem k i _ ⟨?_, ?_, ?_⟩ ?_ ?_
    · have h := small _ (abs_le.2 ⟨by linarith, ang.2⟩)
      simp only [zero_mul, add_zero]
      rw [e, h3']
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have e2 : (-halfSpan (kind (W k) i) - X k i 1) * Δ =
        -((halfSpan (kind (W k) i) - -X k i 1) * Δ) := by ring
      rw [e2, cos_neg]
      have h := small _ (abs_le.2 ⟨by linarith, ang'.2⟩)
      simp only [zero_mul, add_zero]
      rw [e, h3']
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have h := small _ hsΔ
      have h5 := A.ht2
      have h6 : cut (kind (W k) i) (X k i 2) / β ≤ 2 * (1 / β) := by
        rw [div_eq_mul_one_div]; gcongr
      have h7 := mul_le_mul_of_nonneg_left h h3
      simp only [zero_mul, add_zero]
      rw [e, h3']
      linarith
    · have h1 := A.R_lo
      have h2 : 1 / β ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by
        linarith [A.hβ, S.hB])
      simp only; rw [e, h3']; linarith
    · have := S.Δpos; simp; positivity
  have h1 := S.mem_frame'.2 hpt
  rw [← toPl_polar]
  convert h1 using 2
  simp [rot]

/-- Points of large norm lie close to the centre of a group. -/
theorem near_centre {ρ θ : ℝ} {c : ℝ} (hρ : 0 ≤ ρ) (h : ρ • dir θ ∈ bodyPl β Δ m W X)
    (hc : 1 - c / β ≤ ρ) : ∃ k i, |θ / Δ - ctr W k i - X k i 1| ≤ 50 * (B + c) / (β * Δ ^ 2) := by
  have hΔ := S.Δpos
  have hβ := (S.adm 0 0).pos
  have e : θ = θ / Δ * Δ := by field_simp
  rw [← toPl_polar, S.mem_bodyPl, e] at h
  obtain ⟨k, i, -, h1⟩ := S.body_radial hρ h
  refine ⟨k, i, ?_⟩
  have h2 := (abs_le.1 (S.adm k i).R_bd).2
  have h3 : Δ ^ 2 * |θ / Δ - ctr W k i - X k i 1| ≤ 50 * ((B + c) / β) := by
    have : (B + c) / β = B / β + c / β := by ring
    rw [this]; linarith
  rw [le_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h3 hβ.le
  have h5 : β * (50 * ((B + c) / β)) = 50 * (B + c) := by field_simp
  linarith

end Scale

/-- Linear isometries of the plane act on directions by an affine map of slope `±1`. -/
theorem isometry_dir (U : Plane ≃ₗᵢ[ℝ] Plane) : ∃ (e : ℤˣ) (φ : ℝ), ∀ θ,
    U (dir θ) = dir ((e : ℤ) * θ + φ) := by
  obtain ⟨z, hz⟩ := exists_toPl (U (dir 0))
  obtain ⟨ρ, φ, hρ, hzp⟩ := exists_polar z
  have h1 : U (dir 0) = dir φ := by
    have : U (dir 0) = ρ • dir φ := by rw [← hz, hzp, toPl_polar]
    have h2 : ρ = 1 := by
      have := congrArg norm this
      rwa [norm_smul_dir hρ, U.norm_map, norm_dir, eq_comm] at this
    rw [this, h2, one_smul]
  obtain ⟨z', hz'⟩ := exists_toPl (U (dir (π / 2)))
  have h3 : z'.1 * cos φ + z'.2 * sin φ = 0 := by
    rw [← inner_toPl, hz', ← h1, U.inner_map_map]
    simp [dir, PiLp.inner_apply, Fin.sum_univ_two]
  have h4 : z'.1 ^ 2 + z'.2 ^ 2 = 1 := by
    rw [← norm_toPl_sq, hz', U.norm_map, norm_dir, one_pow]
  have hs := sin_sq_add_cos_sq φ
  set σ := -z'.1 * sin φ + z'.2 * cos φ with hσ
  have h5 : z'.1 = -σ * sin φ := by rw [hσ]; linear_combination cos φ * h3 - z'.1 * hs
  have h6 : z'.2 = σ * cos φ := by rw [hσ]; linear_combination sin φ * h3 - z'.2 * hs
  have h7 : σ ^ 2 = 1 := by
    rw [h5, h6] at h4; linear_combination h4 - σ ^ 2 * hs
  have h8 : ∀ θ, U (dir θ) = toPl (cos θ * cos φ - σ * sin θ * sin φ,
      cos θ * sin φ + σ * sin θ * cos φ) := by
    intro θ
    have e : dir θ = cos θ • dir 0 + sin θ • dir (π / 2) := by
      ext i; fin_cases i <;> simp [dir]
    rw [e, map_add, map_smul, map_smul, h1, ← hz', ← toPl_polar, show z' = (z'.1, z'.2) from rfl,
      h5, h6]
    ext i; fin_cases i <;> simp [toPl, dir] <;> ring
  rcases eq_or_eq_neg_of_sq_eq_sq σ 1 (h7.trans (one_pow 2).symm) with h | h
  · refine ⟨1, φ, fun θ => ?_⟩
    rw [h8, h]
    ext i; fin_cases i <;> simp [toPl, dir, cos_add, sin_add] <;> ring
  · refine ⟨-1, φ, fun θ => ?_⟩
    rw [h8, h]
    ext i; fin_cases i <;> simp [toPl, dir, cos_add, sin_add] <;> ring

/-- Nearby points have nearby directions. -/
theorem angle_close {ρ ρ' α α' ε : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ' : 1 / 2 ≤ ρ') (hε : 0 ≤ ε)
    (h : ‖ρ • dir α - ρ' • dir α'‖ ≤ ε) : ∃ n : ℤ, |α - α' - n * (2 * π)| ≤ 4 * ε := by
  have h1 : ‖ρ • dir α - ρ' • dir α'‖ ^ 2 = (ρ - ρ') ^ 2 + 2 * (ρ * ρ') * (1 - cos (α - α')) := by
    rw [← toPl_polar, ← toPl_polar, norm_toPl_sub, sq_sqrt (by positivity), cos_sub]
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq α + ρ' ^ 2 * sin_sq_add_cos_sq α'
  have h2 : ‖ρ • dir α - ρ' • dir α'‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [h1] at h2
  have h3 : 1 / 4 ≤ ρ * ρ' := by
    calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr
  have h4 : 0 ≤ 1 - cos (α - α') := by linarith [cos_le_one (α - α')]
  have h5 : 1 / 2 * (1 - cos (α - α')) ≤ ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 h4
    linarith [sq_nonneg (ρ - ρ')]
  refine ⟨round ((α - α') / (2 * π)), ?_⟩
  set n := round ((α - α') / (2 * π))
  have hpi := pi_pos
  have h6 : |α - α' - n * (2 * π)| ≤ π := by
    have h7 := abs_sub_round ((α - α') / (2 * π))
    have e : α - α' - n * (2 * π) = ((α - α') / (2 * π) - n) * (2 * π) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    calc _ ≤ 1 / 2 * (2 * π) := by gcongr
      _ = π := by ring
  have h8 := cos_le_one_sub_mul_cos_sq h6
  have h9 : cos (α - α' - n * (2 * π)) = cos (α - α') := cos_sub_int_mul_two_pi _ _
  rw [h9] at h8
  set δ := α - α' - n * (2 * π)
  have h10 : δ ^ 2 ≤ π ^ 2 * ε ^ 2 := by
    have : 2 / π ^ 2 * δ ^ 2 ≤ 2 * ε ^ 2 := by linarith
    have h11 := mul_le_mul_of_nonneg_left this (sq_nonneg π)
    have h12 : π ^ 2 * (2 / π ^ 2 * δ ^ 2) = 2 * δ ^ 2 := by field_simp
    linarith
  have h13 : |δ| ≤ π * ε := by
    rw [← mul_pow] at h10
    exact abs_le_of_sq_le_sq h10 (by positivity)
  exact h13.trans (by gcongr; exact pi_le_four)

end PlanarPacking
