module
public import PlanarPacking.Frame

/-!
# Neighbouring groups, and the radial bound for the polygon
-/
@[expose] public section
namespace PlanarPacking
open Real

theorem halfSpan_cases (κ : Bool) : halfSpan κ = 1 / 2 ∨ halfSpan κ = 1 := by
  cases κ <;> simp [halfSpan]

/-- The half span of the group `(k, i)`. -/
noncomputable def hsp (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : ℝ := halfSpan (kind (W k) i)

theorem hsp_cases (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : hsp W k i = 1 / 2 ∨ hsp W k i = 1 :=
  halfSpan_cases _

theorem next_group (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : ∃ k' i',
    ctr W k' i' = ctr W k i + hsp W k i + hsp W k' i' + 1 ∧ 3 / 2 ≤ hsp W k i + hsp W k' i' := by
  fin_cases i
  · refine ⟨k, 1, ?_⟩
    simp only [ctr, hsp]
    cases W k <;> simp [kind, halfSpan, centreOff] <;> constructor <;> ring_nf <;> norm_num
  · refine ⟨k, 2, ?_⟩
    simp only [ctr, hsp]
    cases W k <;> simp [kind, halfSpan, centreOff] <;> constructor <;> ring_nf <;> norm_num
  · refine ⟨k + 1, 0, ?_⟩
    simp only [ctr, hsp]
    cases W k <;> cases W (k + 1) <;> simp [kind, halfSpan, centreOff] <;>
      constructor <;> ring_nf <;> norm_num

theorem prev_group (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : ∃ k' i',
    ctr W k' i' = ctr W k i - hsp W k i - hsp W k' i' - 1 ∧ 3 / 2 ≤ hsp W k i + hsp W k' i' := by
  fin_cases i
  · refine ⟨k - 1, 2, ?_⟩
    simp only [ctr, hsp]
    cases W k <;> cases W (k - 1) <;> simp [kind, halfSpan, centreOff] <;>
      constructor <;> ring_nf <;> norm_num
  · refine ⟨k, 0, ?_⟩
    simp only [ctr, hsp]
    cases W k <;> simp [kind, halfSpan, centreOff] <;> constructor <;> ring_nf <;> norm_num
  · refine ⟨k, 1, ?_⟩
    simp only [ctr, hsp]
    cases W k <;> simp [kind, halfSpan, centreOff] <;> constructor <;> ring_nf <;> norm_num

theorem cos_diff_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cos x - cos y ≤ (y ^ 2 - x ^ 2) / 2 := by
  rw [cos_sub_cos]
  have h1 : 0 ≤ (x + y) / 2 := by linarith
  have h2 : 0 ≤ (y - x) / 2 := by linarith
  have e : sin ((x - y) / 2) = -sin ((y - x) / 2) := by rw [← sin_neg]; congr 1; ring
  rw [e]
  have a3 : |sin ((x + y) / 2)| * |sin ((y - x) / 2)| ≤ (x + y) / 2 * ((y - x) / 2) := by
    have b1 := abs_sin_le_abs (x := (x + y) / 2)
    have b2 := abs_sin_le_abs (x := (y - x) / 2)
    rw [abs_of_nonneg h1] at b1
    rw [abs_of_nonneg h2] at b2
    exact mul_le_mul b1 b2 (abs_nonneg _) h1
  rw [← abs_mul] at a3
  have := le_abs_self (sin ((x + y) / 2) * sin ((y - x) / 2))
  linarith

/-- The position of a normal in its group. -/
theorem ctr_add (W : ℤ → Bool) (k : ℤ) (i : Fin 3) (r : ℕ) :
    ((8 * k + (groupStart (W k) i + r : ℕ) : ℤ) : ℝ) = ctr W k i + r - hsp W k i := by
  have h5 := centreOff_eq (W k) i
  have h6 : 1 ≤ groupSize (W k) i := (two_le_groupSize _ _).trans' (by norm_num)
  have h7 : (centreOff (W k) i : ℝ) =
      2 * groupStart (W k) i + ((groupSize (W k) i : ℝ) - 1) := by
    rw [h5]; push_cast [Nat.cast_sub h6]; ring
  rw [hsp, ← size_eq, ctr, h7]; push_cast; ring

theorem size_hsp (W : ℤ → Bool) (k : ℤ) (i : Fin 3) :
    (groupSize (W k) i : ℝ) = 2 * hsp W k i + 1 := by
  rw [hsp, ← size_eq]; ring

theorem hval_last (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i : Fin 3) :
    ∃ j : ℤ, (j : ℝ) = ctr W k i + hsp W k i ∧
      hval β Δ W X j = (1 + X k i 0 / β) * cos ((hsp W k i - X k i 1) * Δ) := by
  have h2 := two_le_groupSize (W k) i
  have e : ((groupSize (W k) i - 1 : ℕ) : ℝ) = 2 * hsp W k i := by
    rw [Nat.cast_sub (by omega), size_hsp]; push_cast; ring
  refine ⟨8 * k + (groupStart (W k) i + (groupSize (W k) i - 1) : ℕ), ?_, ?_⟩
  · rw [ctr_add, e]; ring
  · rw [hval_group β Δ W X k i _ (by omega), size_eq, e]
    have h0 : 2 * hsp W k i - halfSpan (kind (W k) i) = hsp W k i := by rw [hsp]; ring
    have h1 : hsp W k i ≠ 0 := by rcases hsp_cases W k i with h | h <;> rw [h] <;> norm_num
    rw [h0, height, if_neg h1, sub_zero]

theorem hval_first (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i : Fin 3) :
    ∃ j : ℤ, (j : ℝ) = ctr W k i - hsp W k i ∧
      hval β Δ W X j = (1 + X k i 0 / β) * cos ((-hsp W k i - X k i 1) * Δ) := by
  have h2 := two_le_groupSize (W k) i
  refine ⟨8 * k + (groupStart (W k) i + 0 : ℕ), ?_, ?_⟩
  · rw [ctr_add]; push_cast; ring
  · rw [hval_group β Δ W X k i _ (by omega), size_eq]
    have h0 : ((0 : ℕ) : ℝ) - halfSpan (kind (W k) i) = -hsp W k i := by rw [hsp]; push_cast; ring
    have h1 : -hsp W k i ≠ 0 := by rcases hsp_cases W k i with h | h <;> rw [h] <;> norm_num
    rw [h0, height, if_neg h1, sub_zero]

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

theorem edge_len {a a' s s' R R' w : ℝ} (ha : a = 1 / 2 ∨ a = 1) (ha' : a' = 1 / 2 ∨ a' = 1)
    (haa : 3 / 2 ≤ a + a') (hs : |s| ≤ 1 / 200) (hs' : |s'| ≤ 1 / 200)
    (hR : |R - 1| ≤ B / β) (hR' : |R' - 1| ≤ B / β)
    (h : R * cos ((a + 1 + s) * Δ) + w * sin Δ ≤ R' * cos ((a' + s') * Δ)) :
    w ≤ (2 * a - 1 / 16) * Δ := by
  have hΔ := S.Δpos
  have hΔ1 := S.hΔ1
  have hs := abs_le.1 hs
  have hs' := abs_le.1 hs'
  rcases le_or_gt w 0 with hw | hw
  · exact hw.trans (mul_nonneg (by rcases ha with h | h <;> rw [h] <;> norm_num) hΔ.le)
  have hA := S.adm 0 0
  have h9 := S.invβ
  have h10 : (4 * B + 5) / β = 4 * (B / β) + 5 * (1 / β) := by ring
  have h12 : 0 ≤ 1 / β := by have := hA.pos; positivity
  have a1 : R' * cos ((a' + s') * Δ) ≤ cos ((a' + s') * Δ) + B / β := by
    have : |(R' - 1) * cos ((a' + s') * Δ)| ≤ B / β * 1 := by
      rw [abs_mul]; exact mul_le_mul hR' (abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans hR')
    linarith [(abs_le.1 this).2]
  have a2 : cos ((a + 1 + s) * Δ) - B / β ≤ R * cos ((a + 1 + s) * Δ) := by
    have : |(R - 1) * cos ((a + 1 + s) * Δ)| ≤ B / β * 1 := by
      rw [abs_mul]; exact mul_le_mul hR (abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans hR)
    linarith [(abs_le.1 this).1]
  have a3 := cos_diff_upper (x := (a' + s') * Δ) (y := (a + 1 + s) * Δ)
    (mul_nonneg (by rcases ha' with h | h <;> rw [h] <;> linarith) hΔ.le)
    (mul_le_mul_of_nonneg_right (by
      rcases ha' with h | h <;> rcases ha with h1 | h1 <;> rw [h, h1] <;> linarith) hΔ.le)
  have a4 : ((a + 1 + s) * Δ) ^ 2 - ((a' + s') * Δ) ^ 2 ≤ 2 * ((2 * a - 1 / 10) * Δ ^ 2) := by
    have : (a + 1 + s) ^ 2 - (a' + s') ^ 2 ≤ 2 * (2 * a - 1 / 10) := by
      have b1 : (a + 1 + s) ^ 2 ≤ (a + 1 + 1 / 200) ^ 2 :=
        pow_le_pow_left₀ (by rcases ha with h | h <;> rw [h] <;> linarith) (by linarith) 2
      have b2 : (a' - 1 / 200) ^ 2 ≤ (a' + s') ^ 2 :=
        pow_le_pow_left₀ (by rcases ha' with h | h <;> rw [h] <;> norm_num) (by linarith) 2
      rcases ha' with h | h <;> rcases ha with h1 | h1 <;> rw [h1] at b1 haa ⊢ <;>
        rw [h] at b2 haa ⊢ <;> linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg Δ)
    rw [mul_pow, mul_pow]; linarith
  have a5 : 999 / 1000 * Δ ≤ sin Δ := by
    have h3 := sin_gt_sub_cube hΔ
    have h4 : Δ ^ 3 ≤ Δ * (1 / 100) ^ 2 := by rw [pow_succ']; gcongr
    linarith
  have a6 : w * (999 / 1000 * Δ) ≤ w * sin Δ := by gcongr
  have a7 : 2 * (B / β) ≤ Δ ^ 2 / 2000 := by linarith
  have a8 : w * (999 / 1000) * Δ ≤ (2 * a - 1 / 10 + 1 / 2000) * Δ * Δ := by linarith
  have a9 := le_of_mul_le_mul_right a8 hΔ
  have a10 : (2 * a - 1 / 10 + 1 / 2000) * Δ ≤ 999 / 1000 * ((2 * a - 1 / 16) * Δ) := by
    rw [← mul_assoc]
    gcongr
    rcases ha with h | h <;> rw [h] <;> norm_num
  linarith

theorem frame_right (k : ℤ) (i : Fin 3) (w : ℝ)
    (hw : edgePt (1 + X k i 0 / β) 0 ((hsp W k i - X k i 1) * Δ) w ∈ frameBody β Δ W X k i) :
    w ≤ (2 * hsp W k i - 1 / 16) * Δ := by
  obtain ⟨k', i', h1, h2⟩ := next_group W k i
  obtain ⟨j, h3, h4⟩ := hval_first β Δ W X k' i'
  have h := hw j
  refine S.edge_len (s := -X k i 1) (s' := X k' i' 1) (hsp_cases W k i) (hsp_cases W k' i') h2
    (by rw [abs_neg]; exact S.hs k i) (S.hs k' i') (S.adm k i).R_bd (S.adm k' i').R_bd ?_
  have e : ((j : ℝ) - ctr W k i - X k i 1) * Δ = (hsp W k i - X k i 1) * Δ + Δ := by
    rw [h3, h1]; ring
  have e2 : (hsp W k i + 1 + -X k i 1) * Δ = (hsp W k i - X k i 1) * Δ + Δ := by ring
  have e3 : (-hsp W k' i' - X k' i' 1) * Δ = -((hsp W k' i' + X k' i' 1) * Δ) := by ring
  rw [h4, e, e3, cos_neg] at h
  rw [e2]
  refine le_trans (le_of_eq ?_) h
  generalize (hsp W k i - X k i 1) * Δ = κ
  simp only [edgePt, cos_add, sin_add]
  linear_combination -w * sin Δ * sin_sq_add_cos_sq κ

theorem frame_left (k : ℤ) (i : Fin 3) (w : ℝ)
    (hw : edgePt (1 + X k i 0 / β) 0 ((-hsp W k i - X k i 1) * Δ) w ∈ frameBody β Δ W X k i) :
    -w ≤ (2 * hsp W k i - 1 / 16) * Δ := by
  obtain ⟨k', i', h1, h2⟩ := prev_group W k i
  obtain ⟨j, h3, h4⟩ := hval_last β Δ W X k' i'
  have h := hw j
  refine S.edge_len (s := X k i 1) (s' := -X k' i' 1) (hsp_cases W k i) (hsp_cases W k' i') h2
    (S.hs k i) (by rw [abs_neg]; exact S.hs k' i') (S.adm k i).R_bd (S.adm k' i').R_bd ?_
  have e : ((j : ℝ) - ctr W k i - X k i 1) * Δ = (-hsp W k i - X k i 1) * Δ - Δ := by
    rw [h3, h1]; ring
  have e2 : (hsp W k i + 1 + X k i 1) * Δ = -((-hsp W k i - X k i 1) * Δ - Δ) := by ring
  rw [h4, e] at h
  rw [e2, cos_neg, ← sub_eq_add_neg (hsp W k' i')]
  refine le_trans (le_of_eq ?_) h
  generalize (-hsp W k i - X k i 1) * Δ = κ
  simp only [edgePt, cos_sub, sin_sub]
  linear_combination w * sin Δ * sin_sq_add_cos_sq κ

/-- The radial bound near one vertex, on one side. -/
theorem radial {a s R ρ η : ℝ} (ha : a = 1 / 2 ∨ a = 1) (hs : |s| ≤ 1 / 200)
    (hR : |R - 1| ≤ B / β) (hη : 0 ≤ η) (hη1 : η ≤ 9 / 5 * a - 1 / 200) (hρ : 0 ≤ ρ)
    (h : ρ * cos (η * Δ - (a - s) * Δ) ≤ R * cos ((a - s) * Δ)) :
    ρ ≤ R - Δ ^ 2 * η / 50 := by
  have hΔ := S.Δpos
  have hΔ1 := S.hΔ1
  have hs := abs_le.1 hs
  have hA := S.adm 0 0
  have hB : B / β ≤ 1 / 4000 := hA.Bdiv
  have hR := abs_le.1 hR
  have k : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 10 → 99 / 100 * z ≤ sin z := by
    intro z hz hz1
    rcases eq_or_lt_of_le hz with rfl | hz0
    · simp
    · have := sin_gt_sub_cube hz0
      have h3 : z ^ 3 ≤ z * (1 / 10) ^ 2 := by rw [pow_succ']; gcongr
      linarith
  have ha2 : 1 / 2 ≤ a ∧ a ≤ 1 := by rcases ha with h | h <;> rw [h] <;> norm_num
  have e1 : cos (η * Δ - (a - s) * Δ) - cos ((a - s) * Δ) =
      2 * sin ((a - s - η / 2) * Δ) * sin (η * Δ / 2) := by
    rw [← cos_neg ((a - s) * Δ), cos_sub_cos]
    have x1 : (η * Δ - (a - s) * Δ + -((a - s) * Δ)) / 2 = -((a - s - η / 2) * Δ) := by ring
    have x2 : (η * Δ - (a - s) * Δ - -((a - s) * Δ)) / 2 = η * Δ / 2 := by ring
    rw [x1, x2, sin_neg]; ring
  have b1 : 9 / 200 * Δ ≤ (a - s - η / 2) * Δ := by gcongr; linarith
  have b2 : (a - s - η / 2) * Δ ≤ 2 * (1 / 100) := by gcongr <;> linarith
  have b3 : η * Δ ≤ 2 * (1 / 100) := by gcongr <;> linarith
  have b0 : 0 ≤ η * Δ := by positivity
  have c1 := k _ (by linarith) (by linarith : (a - s - η / 2) * Δ ≤ 1 / 10)
  have c2 := k (η * Δ / 2) (by linarith) (by linarith)
  have c3 : (99 / 100 * (9 / 200 * Δ)) * (99 / 100 * (η * Δ / 2)) ≤
      sin ((a - s - η / 2) * Δ) * sin (η * Δ / 2) :=
    mul_le_mul (by linarith) c2 (by positivity) (le_trans (by positivity) (by linarith : 99 / 100 * (9 / 200 * Δ) ≤ _))
  set C := cos (η * Δ - (a - s) * Δ)
  have c4 : cos ((a - s) * Δ) ≤ C - 22 / 1000 * (Δ ^ 2 * η) * 2 + 0 := by
    linarith [mul_nonneg (sq_nonneg Δ) hη]
  have hC1 : C ≤ 1 := cos_le_one _
  have hC0 : 1 / 2 ≤ C := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    have : |η * Δ - (a - s) * Δ| ≤ 1 := by
      have : (a - s) * Δ ≤ 2 * (1 / 100) := by gcongr <;> linarith
      have : 0 ≤ (a - s) * Δ := mul_nonneg (by linarith) hΔ.le
      rw [abs_le]; constructor <;> linarith
    have := (sq_le_one_iff_abs_le_one _).2 this
    linarith
  have d0 : 0 ≤ Δ ^ 2 * η := by positivity
  have d1 : ρ * C ≤ (R - Δ ^ 2 * η / 50) * C := by
    have d2 : R * cos ((a - s) * Δ) ≤ R * (C - 22 / 1000 * (Δ ^ 2 * η) * 2 + 0) :=
      mul_le_mul_of_nonneg_left c4 (by linarith)
    have d3 : 1 / 2 * (Δ ^ 2 * η) ≤ R * (Δ ^ 2 * η) := by gcongr; linarith
    have d4 : Δ ^ 2 * η * C ≤ Δ ^ 2 * η * 1 := by gcongr
    linarith
  exact le_of_mul_le_mul_right d1 (by linarith)

/-- Every direction is covered by a group. -/
theorem cover (x : ℝ) : ∃ k i, |x - ctr W k i - X k i 1| ≤ 9 / 5 * hsp W k i - 1 / 200 := by
  obtain ⟨k, i, r, hr, hj⟩ := exists_group W ⌊x⌋
  have f0 := Int.floor_le x
  have f1 := Int.lt_floor_add_one x
  have f2 : ((⌊x⌋ : ℤ) : ℝ) = ctr W k i + r - hsp W k i := by rw [← ctr_add, ← hj]
  have hs1 := abs_le.1 (S.hs k i)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha := hsp_cases W k i
  rcases Nat.lt_or_ge (r + 1) (groupSize (W k) i) with h | h
  · refine ⟨k, i, ?_⟩
    have h' : (r : ℝ) + 1 + 1 ≤ groupSize (W k) i := by exact_mod_cast h
    rw [size_hsp] at h'
    rw [abs_le]
    rcases ha with h | h <;> rw [h] at f2 h' ⊢ <;> constructor <;> linarith
  · obtain ⟨k', i', h1, h2⟩ := next_group W k i
    have hs2 := abs_le.1 (S.hs k' i')
    have ha' := hsp_cases W k' i'
    have h' : (groupSize (W k) i : ℝ) = r + 1 := by exact_mod_cast (le_antisymm h hr)
    rw [size_hsp] at h'
    by_cases hx : x - ctr W k i ≤ 9 / 5 * hsp W k i - 1 / 100
    · refine ⟨k, i, ?_⟩
      rw [abs_le]
      rcases ha with h | h <;> rw [h] at f2 h' hx ⊢ <;> constructor <;> linarith
    · refine ⟨k', i', ?_⟩
      push Not at hx
      rw [abs_le]
      rcases ha with h | h <;> rcases ha' with h3 | h3 <;> rw [h, h3] at h2 h1 <;>
        rw [h] at f2 h' hx <;> rw [h3] <;> constructor <;> linarith

/-- The radial bound for the polygon. -/
theorem body_radial {ρ x : ℝ} (hρ : 0 ≤ ρ)
    (hx : (ρ * cos (x * Δ), ρ * sin (x * Δ)) ∈ body β Δ W X) :
    ∃ k i, |x - ctr W k i - X k i 1| ≤ 2 ∧
      ρ ≤ 1 + X k i 0 / β - Δ ^ 2 * |x - ctr W k i - X k i 1| / 50 := by
  obtain ⟨k, i, h⟩ := S.cover x
  have ha := hsp_cases W k i
  refine ⟨k, i, h.trans (by rcases ha with h | h <;> rw [h] <;> norm_num), ?_⟩
  set η := x - ctr W k i - X k i 1 with hη
  rcases le_total 0 η with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    obtain ⟨j, h3, h4⟩ := hval_last β Δ W X k i
    have hj := hx j
    refine S.radial ha (S.hs k i) (S.adm k i).R_bd h0 h hρ ?_
    rw [h4, h3] at hj
    refine le_trans (le_of_eq ?_) hj
    have e : η * Δ - (hsp W k i - X k i 1) * Δ = x * Δ - (ctr W k i + hsp W k i) * Δ := by
      rw [hη]; ring
    rw [e, cos_sub]; ring
  · rw [abs_of_nonpos h0] at h ⊢
    obtain ⟨j, h3, h4⟩ := hval_first β Δ W X k i
    have hj := hx j
    refine S.radial (s := -X k i 1) ha (by rw [abs_neg]; exact S.hs k i) (S.adm k i).R_bd
      (by linarith) h hρ ?_
    rw [h4, h3] at hj
    have e : -η * Δ - (hsp W k i - -X k i 1) * Δ = -(x * Δ - (ctr W k i - hsp W k i) * Δ) := by
      rw [hη]; ring
    have e2 : (-hsp W k i - X k i 1) * Δ = -((hsp W k i - -X k i 1) * Δ) := by ring
    rw [e2, cos_neg] at hj
    refine le_trans (le_of_eq ?_) hj
    rw [e, cos_neg, cos_sub]; ring

end Scale

/-- Rotation of the plane by `θ`. -/
noncomputable def rot (θ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 * cos θ - y.2 * sin θ, y.1 * sin θ + y.2 * cos θ)

theorem mem_frameBody {β Δ : ℝ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ} {k : ℤ} {i : Fin 3}
    {y : ℝ × ℝ} : y ∈ frameBody β Δ W X k i ↔ rot ((ctr W k i + X k i 1) * Δ) y ∈ body β Δ W X := by
  refine forall_congr' fun j => ?_
  have e : ((j : ℝ) - ctr W k i - X k i 1) * Δ = j * Δ - (ctr W k i + X k i 1) * Δ := by ring
  rw [e, cos_sub, sin_sub, rot]
  constructor <;> intro h <;> refine le_trans (le_of_eq ?_) h <;> ring

theorem exists_polar (y : ℝ × ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ y = (ρ * cos θ, ρ * sin θ) := by
  refine ⟨‖(⟨y.1, y.2⟩ : ℂ)‖, Complex.arg ⟨y.1, y.2⟩, norm_nonneg _, ?_⟩
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

theorem isClosed_body (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) :
    IsClosed (body β Δ W X) := by
  rw [body, Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

theorem body_norm {y : ℝ × ℝ} (hy : y ∈ body β Δ W X) : y.1 ^ 2 + y.2 ^ 2 ≤ (1 + B / β) ^ 2 := by
  obtain ⟨ρ, θ, hρ, rfl⟩ := exists_polar y
  have hΔ := S.Δpos
  have e : θ = θ / Δ * Δ := by field_simp
  rw [e] at hy
  obtain ⟨k, i, -, h⟩ := S.body_radial hρ hy
  have h1 := (abs_le.1 (S.adm k i).R_bd).2
  have h2 : 0 ≤ Δ ^ 2 * |θ / Δ - ctr W k i - X k i 1| / 50 := by positivity
  have h3 : ρ ^ 2 ≤ (1 + B / β) ^ 2 := pow_le_pow_left₀ hρ (by linarith) 2
  have := sin_sq_add_cos_sq θ
  calc _ = ρ ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ ≤ _ := by rw [this, mul_one]; exact h3

/-- The polygon satisfies the local hypotheses in the frame of each group. -/
theorem localHyp (k : ℤ) (i : Fin 3) :
    LocalHyp B (hsp W k i) β Δ (X k i 0) (X k i 1) (cut (kind (W k) i) (X k i 2))
      (frameBody β Δ W X k i) := by
  refine ⟨?_, S.frame_own k i, ?_, S.frame_right k i, S.frame_left k i, S.frame_mem k i⟩
  · have : frameBody β Δ W X k i = rot ((ctr W k i + X k i 1) * Δ) ⁻¹' body β Δ W X := by
      ext y; exact mem_frameBody
    rw [this]
    exact (isClosed_body _ _ _ _).measurableSet.preimage (by unfold rot; fun_prop)
  · intro y hy
    have := S.body_norm (mem_frameBody.1 hy)
    refine le_trans (le_of_eq ?_) this
    simp only [rot]
    linear_combination -(y.1 ^ 2 + y.2 ^ 2) * sin_sq_add_cos_sq ((ctr W k i + X k i 1) * Δ)

end Scale
end PlanarPacking
