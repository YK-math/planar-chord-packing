module
public import PlanarPacking.Geom

/-!
# The polygon seen from one of its groups
-/
@[expose] public section
namespace PlanarPacking
open Real

/-- The polygon in the frame of the group `(k, i)`. -/
def frameBody (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i : Fin 3) :
    Set (ℝ × ℝ) :=
  {y | ∀ j : ℤ, y.1 * cos ((j - ctr W k i - X k i 1) * Δ) +
    y.2 * sin ((j - ctr W k i - X k i 1) * Δ) ≤ hval β Δ W X j}

theorem cos_diff_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 10) :
    9 / 10 * ((y ^ 2 - x ^ 2) / 2) ≤ cos x - cos y := by
  rw [cos_sub_cos]
  have h1 : 0 ≤ (x + y) / 2 := by linarith
  have h2 : 0 ≤ (y - x) / 2 := by linarith
  have k : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 10 → 99 / 100 * z ≤ sin z := by
    intro z hz hz1
    rcases eq_or_lt_of_le hz with rfl | hz0
    · simp
    · have := sin_gt_sub_cube hz0
      have h3 : z ^ 3 ≤ z * (1 / 10) ^ 2 := by rw [pow_succ']; gcongr
      linarith
  have a1 := k _ h1 (by linarith)
  have a2 := k _ h2 (by linarith)
  have e : sin ((x - y) / 2) = -sin ((y - x) / 2) := by rw [← sin_neg]; congr 1; ring
  rw [e]
  have a3 : (99 / 100 * ((x + y) / 2)) * (99 / 100 * ((y - x) / 2)) ≤
      sin ((x + y) / 2) * sin ((y - x) / 2) :=
    mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)
  have a4 : 0 ≤ (x + y) / 2 * ((y - x) / 2) := by positivity
  linarith

theorem groupSize_eq (b : Bool) (i : Fin 3) : groupSize b i = if kind b i then 3 else 2 := by
  revert b i; decide

theorem two_le_groupSize (b : Bool) (i : Fin 3) : 2 ≤ groupSize b i := by revert b i; decide

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

/-- The three constraints of the group hold on the polygon. -/
theorem frame_own (k : ℤ) (i : Fin 3) (y : ℝ × ℝ) (hy : y ∈ frameBody β Δ W X k i) :
    Own (halfSpan (kind (W k) i)) β Δ (X k i 0) (X k i 1) (cut (kind (W k) i) (X k i 2)) y := by
  have key : ∀ r : ℕ, r < groupSize (W k) i →
      y.1 * cos ((r - ((groupSize (W k) i : ℝ) - 1) / 2 - X k i 1) * Δ) +
        y.2 * sin ((r - ((groupSize (W k) i : ℝ) - 1) / 2 - X k i 1) * Δ) ≤
      height β Δ (X k i) (r - ((groupSize (W k) i : ℝ) - 1) / 2) := by
    intro r hr
    have h := hy (8 * k + (groupStart (W k) i + r : ℕ))
    rw [hval_group β Δ W X k i r hr] at h
    have h5 := centreOff_eq (W k) i
    have h6 : 1 ≤ groupSize (W k) i := by omega
    have h7 : (centreOff (W k) i : ℝ) =
        2 * groupStart (W k) i + ((groupSize (W k) i : ℝ) - 1) := by
      rw [h5]; push_cast [Nat.cast_sub h6]; ring
    have e : (((8 * k + (groupStart (W k) i + r : ℕ) : ℤ) : ℝ) - ctr W k i - X k i 1) =
        r - ((groupSize (W k) i : ℝ) - 1) / 2 - X k i 1 := by
      rw [ctr, h7]; push_cast; ring
    rwa [e] at h
  have hgs : groupSize (W k) i = if kind (W k) i then 3 else 2 := groupSize_eq _ _
  have hs := S.hs k i
  have hΔ := S.Δpos
  have hΔ1 := S.hΔ1
  generalize kind (W k) i = κ at *
  generalize X k i = x at *
  rw [hgs] at key
  cases κ
  · have k0 := key 0 (by decide)
    have k1 := key 1 (by decide)
    norm_num [height] at k0 k1
    have e1 : (1 / 2 - x 1) * Δ = 1 / 2 * Δ + -x 1 * Δ := by ring
    have e2 : (-(1 / 2) - x 1) * Δ = -(1 / 2 * Δ) + -x 1 * Δ := by ring
    refine ⟨by simpa [halfSpan] using k1, by simpa [halfSpan] using k0, ?_⟩
    simp only [cut, zero_div, sub_zero]
    rw [e1, cos_add, sin_add] at k1
    rw [e2, cos_add, sin_add, cos_neg, sin_neg] at k0
    have hc : 0 < cos (1 / 2 * Δ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by
      linarith [pi_gt_three]⟩
    have : (y.1 * cos (-x 1 * Δ) + y.2 * sin (-x 1 * Δ)) * cos (1 / 2 * Δ) ≤
        ((1 + x 0 / β) * cos (-x 1 * Δ)) * cos (1 / 2 * Δ) := by linarith
    exact le_of_mul_le_mul_right this hc
  · have k0 := key 0 (by decide)
    have k1 := key 1 (by decide)
    have k2 := key 2 (by decide)
    norm_num [height] at k0 k1 k2
    exact ⟨by simpa [halfSpan] using k2, by simpa [halfSpan] using k0, by
      simpa [cut] using k1⟩

/-- A uniform lower bound for the support numbers. -/
theorem hval_lower (j : ℤ) : 1 - 511 / 1000 * Δ ^ 2 - (B + 2) / β ≤ hval β Δ W X j := by
  obtain ⟨k, i, r, hr, rfl⟩ := exists_group W j
  rw [hval_group β Δ W X k i r hr]
  have h3 := groupSize_le (W k) i
  have hβ := (S.adm k i).pos
  have hB := S.hB
  have hb := abs_le.1 (S.hb k i)
  have hs := abs_le.1 (S.hs k i)
  have ht := S.ht2 k i
  have hr1 : (r : ℝ) + 1 ≤ groupSize (W k) i := by exact_mod_cast hr
  have hr2 : (groupSize (W k) i : ℝ) ≤ 3 := by exact_mod_cast h3
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  generalize hp : (r - ((groupSize (W k) i : ℝ) - 1) / 2 : ℝ) = p
  have hp1 : p ≤ 1 := by linarith
  have hp2 : -1 ≤ p := by linarith
  have hc : 1 - 511 / 1000 * Δ ^ 2 ≤ cos ((p - X k i 1) * Δ) := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    have : (p - X k i 1) ^ 2 ≤ (1 + 1 / 200) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg Δ)
    linarith [sq_nonneg Δ]
  have h4 : (if p = 0 then X k i 2 / β else 0) ≤ 2 / β := by
    split_ifs
    · gcongr
    · positivity
  have h5 : -(B / β) ≤ X k i 0 / β * cos ((p - X k i 1) * Δ) := by
    have h6 : |X k i 0 / β * cos ((p - X k i 1) * Δ)| ≤ B / β * 1 := by
      rw [abs_mul, abs_div, abs_of_pos hβ]
      gcongr
      · exact S.hb k i
      · exact abs_cos_le_one _
    linarith [(abs_le.1 h6).1]
  have e : (B + 2) / β = B / β + 2 / β := by ring
  rw [height, e]
  linarith

/-- Far normals do not interfere near the vertex. -/
theorem frame_mem (k : ℤ) (i : Fin 3) (y : ℝ × ℝ)
    (ho : Own (halfSpan (kind (W k) i)) β Δ (X k i 0) (X k i 1)
      (cut (kind (W k) i) (X k i 2)) y) (h1 : 1 / 2 ≤ y.1) (h2 : |y.2| ≤ Δ / 10) :
    y ∈ frameBody β Δ W X k i := by
  intro j
  have A := S.adm k i
  have hΔ := S.Δpos
  have hΔ1 := S.hΔ1
  have hN := S.hΔ
  have hm : (0 : ℝ) < 8 * m := by have := S.hm; positivity
  have hs := abs_le.1 (S.hs k i)
  -- reduce to a normal within a half-turn
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |(j : ℝ) - ctr W k i - X k i 1 + 2 * (8 * m) * n| ≤ 8 * m := by
    refine ⟨-round (((j : ℝ) - ctr W k i - X k i 1) / (2 * (8 * m))), ?_⟩
    have h := abs_sub_round (((j : ℝ) - ctr W k i - X k i 1) / (2 * (8 * m)))
    set z := (j : ℝ) - ctr W k i - X k i 1
    have e : z + 2 * (8 * m) * ((-round (z / (2 * (8 * m))) : ℤ) : ℝ) =
        (z / (2 * (8 * m)) - round (z / (2 * (8 * m)))) * (2 * (8 * m)) := by
      have := div_mul_cancel₀ z (by positivity : (2 * (8 * (m : ℝ))) ≠ 0)
      push_cast
      linear_combination -this
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (8 * m))]
    calc _ ≤ 1 / 2 * (2 * (8 * (m : ℝ))) := by gcongr
      _ = _ := by ring
  have hang : ((((j + 8 * m * (2 * n) : ℤ) : ℝ) - ctr W k i - X k i 1) * Δ) =
      ((j : ℝ) - ctr W k i - X k i 1) * Δ + n * (2 * π) := by
    push_cast
    rw [← hN]; ring
  have hhv := S.hval_period_int j (2 * n)
  have hc := cos_add_int_mul_two_pi (((j : ℝ) - ctr W k i - X k i 1) * Δ) n
  have hsn := sin_add_int_mul_two_pi (((j : ℝ) - ctr W k i - X k i 1) * Δ) n
  rw [← hang] at hc hsn
  rw [← hhv, ← hc, ← hsn]
  have hn' : |((j + 8 * m * (2 * n) : ℤ) : ℝ) - ctr W k i - X k i 1| ≤ 8 * m := by
    refine le_trans (le_of_eq ?_) hn
    congr 1; push_cast; ring
  clear hc hsn hhv hang hn
  generalize j + 8 * m * (2 * n) = j' at *
  clear n
  -- the normals of the group itself
  by_cases hin : ∃ r : ℕ, r < groupSize (W k) i ∧ j' = 8 * k + (groupStart (W k) i + r : ℕ)
  · obtain ⟨r, hr, rfl⟩ := hin
    rw [hval_group β Δ W X k i r hr]
    have h5 := centreOff_eq (W k) i
    have h6 : 1 ≤ groupSize (W k) i := by omega
    have h7 : (centreOff (W k) i : ℝ) =
        2 * groupStart (W k) i + ((groupSize (W k) i : ℝ) - 1) := by
      rw [h5]; push_cast [Nat.cast_sub h6]; ring
    have e : (((8 * k + (groupStart (W k) i + r : ℕ) : ℤ) : ℝ) - ctr W k i - X k i 1) =
        r - ((groupSize (W k) i : ℝ) - 1) / 2 - X k i 1 := by
      rw [ctr, h7]; push_cast; ring
    rw [e]
    have hgs : groupSize (W k) i = if kind (W k) i then 3 else 2 := groupSize_eq _ _
    obtain ⟨o1, o2, o3⟩ := ho
    generalize kind (W k) i = κ at *
    rw [hgs] at hr ⊢
    cases κ
    · have : r < 2 := by simpa using hr
      interval_cases r
      · norm_num [height, halfSpan] at o2 ⊢; exact o2
      · norm_num [height, halfSpan] at o1 ⊢; exact o1
    · have : r < 3 := by simpa using hr
      interval_cases r
      · norm_num [height, halfSpan] at o2 ⊢; exact o2
      · norm_num [height, cut] at o3 ⊢; exact o3
      · norm_num [height, halfSpan] at o1 ⊢; exact o1
  -- the other normals
  · have hfar : 3 / 2 ≤ |(j' : ℝ) - ctr W k i| := by
      have h5 := centreOff_eq (W k) i
      have h6 : 2 ≤ groupSize (W k) i := two_le_groupSize _ _
      have h8 : 2 * j' + 3 ≤ 16 * k + centreOff (W k) i ∨
          16 * k + centreOff (W k) i + 3 ≤ 2 * j' := by
        by_contra hcon
        push Not at hcon
        refine hin ⟨(j' - 8 * k - groupStart (W k) i).toNat, ?_, ?_⟩ <;> omega
      rw [le_abs, ctr]
      rcases h8 with h8 | h8
      · right
        have : (2 * j' + 3 : ℝ) ≤ 16 * k + centreOff (W k) i := by exact_mod_cast h8
        linarith
      · left
        have : (16 * k + centreOff (W k) i + 3 : ℝ) ≤ 2 * j' := by exact_mod_cast h8
        linarith
    refine le_trans ?_ (S.hval_lower j')
    set z := (j' : ℝ) - ctr W k i - X k i 1 with hz
    have hz1 : 7 / 5 ≤ |z| := by
      have := abs_sub_abs_le_abs_sub ((j' : ℝ) - ctr W k i) (X k i 1)
      have := S.hs k i
      linarith
    have hψ1 : 7 / 5 * Δ ≤ |z| * Δ := by gcongr
    have hψ2 : |z| * Δ ≤ π := by rw [← hN]; gcongr
    have e1 : cos (z * Δ) = cos (|z| * Δ) := by
      rw [← cos_abs (z * Δ), abs_mul, abs_of_pos hΔ]
    have e2 : y.2 * sin (z * Δ) ≤ |y.2| * sin (|z| * Δ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
      rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [abs_of_nonneg]
        exact sin_nonneg_of_nonneg_of_le_pi (h ▸ by positivity) (h ▸ hψ2)
      · rw [neg_mul, sin_neg, ← abs_neg, abs_of_nonneg]
        rw [← sin_neg, ← neg_mul]
        exact sin_nonneg_of_nonneg_of_le_pi (h ▸ by positivity) (h ▸ hψ2)
    rw [e1]
    set ψ := |z| * Δ with hψ
    -- monotonicity in the angle
    have hsinlow : 13 / 10 * Δ ≤ sin (7 / 5 * Δ) := by
      have h3 := sin_gt_sub_cube (x := 7 / 5 * Δ) (by positivity)
      have h4 : (7 / 5 * Δ) ^ 3 ≤ (7 / 5 * Δ) * (7 / 5 * (1 / 100)) ^ 2 := by
        rw [pow_succ']; gcongr
      linarith
    have mono : y.1 * cos ψ + |y.2| * sin ψ ≤
        y.1 * cos (7 / 5 * Δ) + |y.2| * sin (7 / 5 * Δ) := by
      have a1 := cos_sub_cos ψ (7 / 5 * Δ)
      have a2 := sin_sub_sin ψ (7 / 5 * Δ)
      set M := (ψ + 7 / 5 * Δ) / 2 with hM
      set D := (ψ - 7 / 5 * Δ) / 2 with hD
      have hD0 : 0 ≤ sin D := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hMs : |y.2| * cos M ≤ y.1 * sin M := by
        have hM0 : 7 / 5 * Δ ≤ M := by linarith
        have hMs0 : 0 ≤ sin M := sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [pi_gt_three])
        rcases le_or_gt M (π / 2) with hle | hgt
        · have b1 : sin (7 / 5 * Δ) ≤ sin M :=
            sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) hle hM0
          have b2 : 0 ≤ cos M := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hle
          calc |y.2| * cos M ≤ Δ / 10 * 1 := mul_le_mul h2 (cos_le_one _) b2 (by positivity)
            _ ≤ 1 / 2 * (13 / 10 * Δ) := by linarith
            _ ≤ y.1 * sin M := by gcongr; linarith
        · have b1 : cos M ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hgt.le (by
            linarith [pi_gt_three])
          exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) b1).trans (by positivity)
      have := mul_le_mul_of_nonneg_left hMs hD0
      have e3 : y.1 * cos ψ + |y.2| * sin ψ - (y.1 * cos (7 / 5 * Δ) + |y.2| * sin (7 / 5 * Δ))
          = 2 * (sin D * (|y.2| * cos M) - sin D * (y.1 * sin M)) := by
        linear_combination y.1 * a1 + |y.2| * a2
      linarith
    have hy1 : y.1 ≤ 1 + X k i 0 / β := by
      have := A.loss ho (by linarith) h2
      have h5 := A.R_lo
      refine le_of_sq_le_sq ?_ (by linarith)
      have : 0 ≤ Δ * |y.2| := by positivity
      linarith [sq_nonneg y.2]
    have hy1' : y.1 ≤ 1 + B / β := by linarith [(abs_le.1 A.R_bd).2]
    have hcos : cos (7 / 5 * Δ) ≤ 1 - 97 / 100 * Δ ^ 2 := by
      have h5 := cos_le_one_sub_sq_div_two_add_pow_four (7 / 5 * Δ)
      have h6 : Δ ^ 4 ≤ Δ ^ 2 * (1 / 100) ^ 2 := by
        rw [show Δ ^ 4 = Δ ^ 2 * Δ ^ 2 by ring]; gcongr
      linarith [sq_nonneg Δ]
    have hcos0 : 0 ≤ cos (7 / 5 * Δ) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
    have hBβ : 0 ≤ B / β := div_nonneg (by linarith [S.hB]) A.pos.le
    have t1 : y.1 * cos (7 / 5 * Δ) ≤ 1 - 97 / 100 * Δ ^ 2 + B / β := by
      calc y.1 * cos (7 / 5 * Δ) ≤ (1 + B / β) * cos (7 / 5 * Δ) := by gcongr
        _ ≤ cos (7 / 5 * Δ) + B / β * 1 := by
          rw [add_mul, one_mul]; gcongr; exact cos_le_one _
        _ ≤ _ := by linarith
    have t2 : |y.2| * sin (7 / 5 * Δ) ≤ Δ / 10 * (7 / 5 * Δ) := by
      have : 0 ≤ sin (7 / 5 * Δ) := le_trans (by positivity) hsinlow
      gcongr
      exact (sin_lt (by positivity)).le
    have h9 := S.invβ
    have h10 : (4 * B + 5) / β = 4 * (B / β) + 5 / β := by ring
    have h11 : (B + 2) / β = B / β + 2 / β := by ring
    have h12 : 0 ≤ 1 / β := by have := A.pos; positivity
    have h13 : 2 / β = 2 * (1 / β) := by ring
    have h14 : 5 / β = 5 * (1 / β) := by ring
    rw [h11, h13]
    rw [h10, h14] at h9
    linarith [sq_nonneg Δ]

end Scale
end PlanarPacking
