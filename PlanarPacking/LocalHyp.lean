module
public import PlanarPacking.Energy

/-!
# A group in its own frame

The frame has its first axis through the virtual vertex `(R, 0)`, `R = 1 + b / β`, of the group.
The normals of the group make angles `(a - s) Δ`, `-s Δ`, `(-a - s) Δ` with this axis.
`LocalHyp` lists the properties of the polygon, seen in this frame, that enter the analysis.
-/
@[expose] public section
namespace PlanarPacking
open Real

/-- The point `X - τ n + w n^⊥`, where `X = (R, 0)` and `n` is the unit vector of angle `κ`. -/
noncomputable def edgePt (R τ κ w : ℝ) : ℝ × ℝ :=
  (R - τ * cos κ - w * sin κ, -τ * sin κ + w * cos κ)

/-- The point with rescaled coordinates `(v, u)`. -/
noncomputable def locPt (β Δ R v u : ℝ) : ℝ × ℝ := (R - u / β, v / (β * Δ))

/-- `(|x + y| / 2) ^ β`. -/
noncomputable def ker (β : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (((x.1 + y.1) / 2) ^ 2 + ((x.2 + y.2) / 2) ^ 2) ^ (β / 2)

/-- The three constraints of a group. -/
def Own (a β Δ b s t : ℝ) (y : ℝ × ℝ) : Prop :=
  y.1 * cos ((a - s) * Δ) + y.2 * sin ((a - s) * Δ) ≤ (1 + b / β) * cos ((a - s) * Δ) ∧
  y.1 * cos ((-a - s) * Δ) + y.2 * sin ((-a - s) * Δ) ≤ (1 + b / β) * cos ((-a - s) * Δ) ∧
  y.1 * cos (-s * Δ) + y.2 * sin (-s * Δ) ≤ (1 + b / β) * cos (-s * Δ) - t / β

structure LocalHyp (B a β Δ b s t : ℝ) (K : Set (ℝ × ℝ)) : Prop where
  meas : MeasurableSet K
  own : ∀ y ∈ K, Own a β Δ b s t y
  norm : ∀ y ∈ K, y.1 ^ 2 + y.2 ^ 2 ≤ (1 + B / β) ^ 2
  right : ∀ w, edgePt (1 + b / β) 0 ((a - s) * Δ) w ∈ K → w ≤ (2 * a - 1 / 16) * Δ
  left : ∀ w, edgePt (1 + b / β) 0 ((-a - s) * Δ) w ∈ K → -w ≤ (2 * a - 1 / 16) * Δ
  mem : ∀ y : ℝ × ℝ, Own a β Δ b s t y → 1 / 2 ≤ y.1 → |y.2| ≤ Δ / 10 → y ∈ K

/-- Admissible parameters. -/
structure Admissible (B a β Δ b s t : ℝ) : Prop where
  hB : 1 ≤ B
  ha : 1 / 2 ≤ a
  ha1 : a ≤ 1
  hβ : 1000 * (4 * B + 5) ≤ β
  hΔ : 0 < Δ
  hΔ1 : Δ ≤ 1 / 100
  hM : 3 ≤ β * Δ ^ 2
  hb : |b| ≤ B
  hs : |s| ≤ 1 / 200
  ht : 0 ≤ t
  ht2 : t ≤ 2

theorem Own.reflect {a β Δ b s t : ℝ} {y : ℝ × ℝ} (h : Own a β Δ b s t y) :
    Own a β Δ b (-s) t (y.1, -y.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [show (a - -s) * Δ = -((-a - s) * Δ) by ring, cos_neg, sin_neg]; simpa using h2
  · rw [show (-a - -s) * Δ = -((a - s) * Δ) by ring, cos_neg, sin_neg]; simpa using h1
  · rw [show - -s * Δ = -(-s * Δ) by ring, cos_neg, sin_neg]; simpa using h3

theorem edgePt_reflect (R τ κ w : ℝ) :
    ((edgePt R τ κ w).1, -(edgePt R τ κ w).2) = edgePt R τ (-κ) (-w) := by
  simp [edgePt]; ring

theorem LocalHyp.reflect {B a β Δ b s t : ℝ} {K : Set (ℝ × ℝ)} (h : LocalHyp B a β Δ b s t K) :
    LocalHyp B a β Δ b (-s) t ((fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.meas.preimage (by fun_prop)
  · intro y hy; simpa using (h.own _ hy).reflect
  · intro y hy; simpa using h.norm _ hy
  · intro w hw
    have := h.left (-w) (by
      rw [Set.mem_preimage, edgePt_reflect] at hw
      convert hw using 2; ring)
    simpa using this
  · intro w hw
    have := h.right (-w) (by
      rw [Set.mem_preimage, edgePt_reflect] at hw
      convert hw using 2; ring)
    simpa using this
  · intro y hy h1 h2
    exact h.mem _ (by simpa using hy.reflect) h1 (by simpa using h2)

theorem Admissible.reflect {B a β Δ b s t : ℝ} (h : Admissible B a β Δ b s t) :
    Admissible B a β Δ b (-s) t := by
  cases h; constructor <;> first | assumption | (rw [abs_neg]; assumption)

section Bounds
variable {B a β Δ b s t : ℝ} (h : Admissible B a β Δ b s t)
include h

theorem Admissible.pos : 0 < β := by have := h.hB; have := h.hβ; linarith

theorem Admissible.Bdiv : B / β ≤ 1 / 4000 := by
  have := h.hB; have := h.hβ
  rw [div_le_iff₀ h.pos]; linarith

theorem Admissible.R_bd : |1 + b / β - 1| ≤ B / β := by
  rw [add_sub_cancel_left, abs_div, abs_of_pos h.pos]
  exact div_le_div_of_nonneg_right h.hb h.pos.le

theorem Admissible.R_lo : 3999 / 4000 ≤ 1 + b / β := by
  have := (abs_le.1 h.R_bd).1; have := h.Bdiv; linarith

theorem Admissible.R_hi : 1 + b / β ≤ 4001 / 4000 := by
  have := (abs_le.1 h.R_bd).2; have := h.Bdiv; linarith

theorem Admissible.angle : 0 < (a - s) * Δ ∧ (a - s) * Δ ≤ 1 / 50 := by
  have := abs_le.1 h.hs; have := h.ha; have := h.ha1; have := h.hΔ; have := h.hΔ1
  constructor
  · exact mul_pos (by linarith) h.hΔ
  · calc (a - s) * Δ ≤ (1 + 1) * (1 / 100) := by gcongr <;> linarith
      _ = _ := by norm_num

theorem Admissible.sin_lo : 999 / 1000 * ((a - s) * Δ) ≤ sin ((a - s) * Δ) := by
  obtain ⟨h1, h2⟩ := h.angle
  have := sin_gt_sub_cube h1
  have h3 : ((a - s) * Δ) ^ 3 ≤ ((a - s) * Δ) * (1 / 50) ^ 2 := by
    rw [pow_succ']; gcongr
  linarith

theorem Admissible.cos_lo : 999 / 1000 ≤ cos ((a - s) * Δ) := by
  obtain ⟨h1, h2⟩ := h.angle
  have := one_sub_sq_div_two_le_cos (x := (a - s) * Δ)
  have h3 : ((a - s) * Δ) ^ 2 ≤ (1 / 50) ^ 2 := by gcongr
  linarith

/-- The constant used in the domination. -/
noncomputable def domC (B : ℝ) : ℝ := 3 * B + 5

theorem Admissible.sq_le : (1 + B / β) ^ 2 ≤ 1 + 3 * B / β := by
  have h1 := h.Bdiv
  have h2 : 0 ≤ B / β := div_nonneg (by linarith [h.hB]) h.pos.le
  have h3 : (B / β) ^ 2 ≤ B / β := by rw [sq]; exact mul_le_of_le_one_left h2 (by linarith)
  have h4 : 3 * B / β = 3 * (B / β) := by ring
  linarith

/-- A point below the upper edge of the group loses radius in proportion to `y₂`. -/
theorem Admissible.loss_pos {y : ℝ × ℝ} (hy : Own a β Δ b s t y) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    (h3 : y.2 ≤ Δ / 10) :
    y.1 ^ 2 + y.2 ^ 2 ≤ (1 + b / β) ^ 2 - 1 / 64 * (Δ * y.2) := by
  have e1 := hy.1
  have hs := abs_le.1 h.hs
  have hc := h.cos_lo
  have hsn := h.sin_lo
  have hRl := h.R_lo
  have hΔ := h.hΔ
  generalize 1 + b / β = R at *
  have h4 : 49 / 100 * Δ ≤ sin ((a - s) * Δ) := by
    have : 495 / 1000 * Δ ≤ (a - s) * Δ := by gcongr; linarith [h.ha]
    linarith
  have h5 : y.1 ≤ R - 49 / 100 * (Δ * y.2) := by
    have a1 : (y.1 - R) * cos ((a - s) * Δ) ≤ -(49 / 100 * (Δ * y.2)) := by
      have : 49 / 100 * Δ * y.2 ≤ sin ((a - s) * Δ) * y.2 := by gcongr
      linarith
    by_contra hcon
    push Not at hcon
    have a2 : -(49 / 100 * (Δ * y.2)) * cos ((a - s) * Δ) < (y.1 - R) * cos ((a - s) * Δ) := by
      gcongr; linarith
    have a3 : 49 / 100 * (Δ * y.2) * cos ((a - s) * Δ) ≤ 49 / 100 * (Δ * y.2) * 1 := by
      gcongr; exact cos_le_one _
    linarith
  have h6 : y.1 ^ 2 ≤ (R - 49 / 100 * (Δ * y.2)) ^ 2 := by gcongr
  have h7 : y.2 ^ 2 ≤ Δ / 10 * y.2 := by rw [sq]; gcongr
  have h0 : 0 ≤ Δ * y.2 := by positivity
  have h8 : (Δ * y.2) ^ 2 ≤ Δ * y.2 * (1 / 1000) := by
    rw [sq]; gcongr
    calc Δ * y.2 ≤ 1 / 100 * (1 / 10) := by gcongr <;> linarith [h.hΔ1]
      _ = _ := by norm_num
  have h9 : 3999 / 4000 * (Δ * y.2) ≤ R * (Δ * y.2) := by gcongr
  linarith

theorem Admissible.loss {y : ℝ × ℝ} (hy : Own a β Δ b s t y) (h1 : 0 ≤ y.1)
    (h3 : |y.2| ≤ Δ / 10) :
    y.1 ^ 2 + y.2 ^ 2 ≤ (1 + b / β) ^ 2 - 1 / 64 * (Δ * |y.2|) := by
  rcases le_total 0 y.2 with h2 | h2
  · rw [abs_of_nonneg h2] at h3 ⊢; exact h.loss_pos hy h1 h2 h3
  · rw [abs_of_nonpos h2] at h3 ⊢
    simpa using h.reflect.loss_pos hy.reflect h1 (by simpa using h2) h3

theorem Admissible.Rsq_le : (1 + b / β) ^ 2 ≤ (1 + B / β) ^ 2 := by
  have := (abs_le.1 h.R_bd).2; have := h.R_lo
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- A point of the outer edge. -/
theorem Admissible.outer {K : Set (ℝ × ℝ)} (hK : LocalHyp B a β Δ b s t K) {w : ℝ}
    (hw : edgePt (1 + b / β) 0 ((a - s) * Δ) w ∈ K) :
    0 ≤ w ∧ w ≤ 2 * Δ ∧
      (edgePt (1 + b / β) 0 ((a - s) * Δ) w).1 ^ 2 + (edgePt (1 + b / β) 0 ((a - s) * Δ) w).2 ^ 2 ≤
        (1 + b / β) ^ 2 - 1 / 64 * (Δ * w) ∧
      1 / 2 ≤ (edgePt (1 + b / β) 0 ((a - s) * Δ) w).1 := by
  have hs := abs_le.1 h.hs
  have hΔ := h.hΔ
  have ha := h.ha
  have ha1 := h.ha1
  have h2 := hK.right w hw
  have h1 : 0 ≤ w := by
    have e := (hK.own _ hw).2.1
    have e2 : w * sin ((2 * a) * Δ) ≥ 0 := by
      have e3 : (2 * a) * Δ = (a - s) * Δ - (-a - s) * Δ := by ring
      rw [e3, sin_sub]
      simp only [edgePt] at e
      linarith
    have e4 : 0 < sin ((2 * a) * Δ) := sin_pos_of_pos_of_lt_pi (by positivity) (by
      have : 2 * a * Δ ≤ 2 * 1 * (1 / 100) := by gcongr; exact h.hΔ1
      linarith [pi_gt_three])
    exact nonneg_of_mul_nonneg_left e2 e4
  have h3 : w ≤ 2 * Δ := h2.trans (by gcongr; linarith)
  refine ⟨h1, h3, ?_, ?_⟩
  · have e1 : (edgePt (1 + b / β) 0 ((a - s) * Δ) w).1 ^ 2 +
        (edgePt (1 + b / β) 0 ((a - s) * Δ) w).2 ^ 2
        = (1 + b / β) ^ 2 - w * (2 * ((1 + b / β) * sin ((a - s) * Δ)) - w) := by
      simp only [edgePt]
      linear_combination w ^ 2 * sin_sq_add_cos_sq ((a - s) * Δ)
    rw [e1]
    have hsn := h.sin_lo
    have hsn0 : 0 ≤ sin ((a - s) * Δ) := le_trans (by have := h.angle.1; positivity) hsn
    have h4 : 3999 / 4000 * (999 / 1000 * ((a - s) * Δ)) ≤ (1 + b / β) * sin ((a - s) * Δ) := by
      have := h.R_lo
      have := h.angle.1.le
      gcongr
    have h5 : s * Δ ≤ 1 / 200 * Δ := by gcongr; exact hs.2
    have h5' : -(1 / 200) * Δ ≤ s * Δ := by gcongr; exact hs.1
    have h6 : a * Δ ≤ 1 * Δ := by gcongr
    have h7 : 1 / 64 * Δ ≤ 2 * ((1 + b / β) * sin ((a - s) * Δ)) - w := by linarith
    have h8 : w * (1 / 64 * Δ) ≤ w * (2 * ((1 + b / β) * sin ((a - s) * Δ)) - w) := by gcongr
    linarith
  · simp only [edgePt]
    have h4 : w * sin ((a - s) * Δ) ≤ 2 * (1 / 100) * 1 :=
      (mul_le_mul_of_nonneg_left (sin_le_one _) h1).trans
        (mul_le_mul_of_nonneg_right (h3.trans (by gcongr; exact h.hΔ1)) zero_le_one)
    have := h.R_lo
    linarith

/-- A point of the central edge. -/
theorem Admissible.central {K : Set (ℝ × ℝ)} (hK : LocalHyp B a β Δ b s t K) {w : ℝ}
    (hw : edgePt (1 + b / β) (t / β) (-s * Δ) w ∈ K) :
    |w| ≤ 5 / (β * Δ) := by
  have hβ := h.pos
  have hΔ := h.hΔ
  have ha := h.ha
  have hsa : 49 / 100 * Δ ≤ sin (a * Δ) := by
    have h1 : 0 < a * Δ := by positivity
    have h2 : a * Δ ≤ 1 * (1 / 100) := by gcongr; exacts [h.ha1, h.hΔ1]
    have := sin_gt_sub_cube h1
    have h3 : (a * Δ) ^ 3 ≤ (a * Δ) * (1 / 100) ^ 2 := by rw [pow_succ']; gcongr; linarith
    have h4 : 1 / 2 * Δ ≤ a * Δ := by gcongr
    linarith
  have htβ : t / β * cos (a * Δ) ≤ 2 / β * 1 := by
    have := h.ht; have := h.ht2
    have hc : 0 ≤ cos (a * Δ) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have : 0 < a * Δ := by positivity
          linarith [pi_gt_three])
      (by have : a * Δ ≤ 1 * (1 / 100) := by gcongr; exacts [h.ha1, h.hΔ1]
          linarith [pi_gt_three])
    gcongr
    exact cos_le_one _
  obtain ⟨e1, e2, -⟩ := hK.own _ hw
  have k1 : w * sin (a * Δ) ≤ t / β * cos (a * Δ) := by
    have a1 : a * Δ = (a - s) * Δ - (-s * Δ) := by ring
    rw [a1, sin_sub, cos_sub]
    simp only [edgePt] at e1
    linarith
  have k2 : -w * sin (a * Δ) ≤ t / β * cos (a * Δ) := by
    have a1 : a * Δ = (-s * Δ) - (-a - s) * Δ := by ring
    rw [a1, sin_sub, cos_sub]
    simp only [edgePt] at e2
    linarith
  have k3 : |w| * sin (a * Δ) ≤ 2 / β := by
    rcases abs_cases w with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith
  rw [le_div_iff₀ (by positivity)]
  have k4 : |w| * (49 / 100 * Δ) ≤ 2 / β := le_trans (by gcongr) k3
  rw [le_div_iff₀ hβ] at k4
  have : 0 ≤ |w| * (β * Δ) := by positivity
  linarith

end Bounds
end PlanarPacking
