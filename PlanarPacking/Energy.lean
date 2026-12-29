module
public import Mathlib

/-!
# The energy estimate behind the dominated convergence

`x` is a point of an edge and `y` a point of the body, both in the frame whose first axis passes
through the vertex `(R, 0)` of a group.  The inequality `energy_bound` controls
`β (ρ² - 1) / 2`, `ρ = |x + y| / 2`, by the three rescaled coordinates, with constants independent
of the number of groups.
-/
@[expose] public section
namespace PlanarPacking

/-- The transversal coordinate when `y` is not close to the axis. -/
theorem loss_large {c Δ q e f r x y D S : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΔ : 0 < Δ)
    (hq : 0 ≤ q) (hq2 : q ≤ 2 * Δ) (he : 0 ≤ e) (hef : c * e ≤ c * f)
    (hD : c * (Δ * q) ≤ D) (hS : 0 ≤ S) (hr : r = |x - y|) (hrS : r ^ 2 ≤ S) (g : ℝ) (hg : 0 ≤ g)
    (hge : Δ * g = e) (hgf : g ^ 2 ≤ f)
    (hx : |x| ≤ q + g) (hy : Δ / 10 < |y|) :
    c * (Δ * |y|) ≤ 2 * D + 10 * S + 2 * (c * f) ∧
      c * y ^ 2 ≤ 8 * D + 2 * S + 4 * (c * f) := by
  have hr0 : 0 ≤ r := hr ▸ abs_nonneg _
  have h1 : |y| ≤ |x| + r := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at this; linarith
  have h2 : Δ * |y| ≤ Δ * q + e + Δ * r := by
    calc Δ * |y| ≤ Δ * (q + g + r) := by gcongr; linarith
      _ = _ := by rw [mul_add, mul_add, hge]
  have h3 : Δ * r ≤ 5 * r ^ 2 + Δ * |y| / 2 := by
    have a1 : Δ * r ≤ 5 * r ^ 2 + Δ ^ 2 / 20 := by linarith [sq_nonneg (10 * r - Δ)]
    have a2 : Δ * (Δ / 10) ≤ Δ * |y| := by gcongr
    linarith
  have h4 : Δ * |y| ≤ 2 * (Δ * q) + 2 * e + 10 * S := by linarith
  have hx22 : x ^ 2 ≤ 4 * (Δ * q) + 2 * f := by
    have a1 : x ^ 2 ≤ (q + g) ^ 2 := by rw [← sq_abs]; gcongr
    have a2 : q * q ≤ (2 * Δ) * q := by gcongr
    linarith [sq_nonneg (q - g)]
  have h5 : y ^ 2 ≤ 2 * x ^ 2 + 2 * S := by
    have a1 : (x - y) ^ 2 ≤ S := by rw [← sq_abs, ← hr]; exact hrS
    linarith [sq_nonneg (2 * x - y)]
  have hcS : c * S ≤ 1 * S := by gcongr
  constructor
  · have := mul_le_mul_of_nonneg_left h4 hc.le
    linarith
  · have := mul_le_mul_of_nonneg_left h5 hc.le
    have := mul_le_mul_of_nonneg_left hx22 hc.le
    linarith

/-- The radial coordinate for `y` in the half-plane of the vertex. -/
theorem loss_radial {R e y₁ y₂ D : ℝ} (he : 0 ≤ e) (hR1 : -e ≤ R - 1) (hR2 : R - 1 ≤ e)
    (he1 : e ≤ 1 / 100) (hy : 0 ≤ y₁) (hD : D = 1 + e - (y₁ ^ 2 + y₂ ^ 2)) (hD0 : 0 ≤ D) :
    |R - y₁| ≤ 2 * (4 * e + D + y₂ ^ 2) := by
  have h0 : |R ^ 2 - y₁ ^ 2| ≤ 4 * e + D + y₂ ^ 2 := by
    have a1 : (R - 1) * (R + 1) ≤ e * (R + 1) := mul_le_mul_of_nonneg_right hR2 (by linarith)
    have a2 : -e * (R + 1) ≤ (R - 1) * (R + 1) := mul_le_mul_of_nonneg_right hR1 (by linarith)
    have a3 : e * R ≤ e * 2 := by gcongr; linarith
    have := sq_nonneg y₂
    rw [abs_le]; constructor <;> linarith
  have h1 : |R - y₁| * (R + y₁) = |R ^ 2 - y₁ ^ 2| := by
    rw [show R ^ 2 - y₁ ^ 2 = (R - y₁) * (R + y₁) by ring, abs_mul,
      abs_of_nonneg (a := R + y₁) (by linarith)]
  have h2 : |R - y₁| * (1 / 2) ≤ |R - y₁| * (R + y₁) := by gcongr; linarith
  linarith

/-- The purely algebraic estimate. `D₁`, `D₂` measure radial losses and `S` is the squared
distance. -/
theorem loss_bound {c C β Δ R q x₁ x₂ y₁ y₂ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hβ : 100 * C ≤ β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1 / 100) (hM : 1 ≤ β * Δ ^ 2)
    (hR : |R - 1| ≤ C / β)
    (hq : 0 ≤ q) (hq2 : q ≤ 2 * Δ)
    (hx : x₁ ^ 2 + x₂ ^ 2 ≤ 1 + C / β - c * (Δ * q)) (hx1 : 1 / 2 ≤ x₁)
    (hx2 : |x₂| ≤ q + C / (β * Δ))
    (hy : y₁ ^ 2 + y₂ ^ 2 ≤ 1 + C / β)
    (hy2 : 0 ≤ y₁ → |y₂| ≤ Δ / 10 → y₁ ^ 2 + y₂ ^ 2 ≤ 1 + C / β - c * (Δ * |y₂|)) :
    c * (Δ * q + |R - y₁| + Δ * |y₂|) ≤
      100 * ((1 + C / β - (x₁ ^ 2 + x₂ ^ 2)) + (1 + C / β - (y₁ ^ 2 + y₂ ^ 2)) +
        ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2)) + c * (100 * (C ^ 2 / β)) := by
  have hβ0 : 0 < β := by linarith
  have he0 : 0 ≤ C / β := by positivity
  have he1 : C / β ≤ 1 / 100 := by rw [div_le_iff₀ hβ0]; linarith
  have hCe : C / β ≤ C ^ 2 / β := by gcongr; nlinarith
  have hf0 : 0 ≤ C ^ 2 / β := by positivity
  have hsq : (C / (β * Δ)) ^ 2 ≤ C ^ 2 / β := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hβ0]
    have : β * 1 ≤ β * (β * Δ ^ 2) := by gcongr
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCd : Δ * (C / (β * Δ)) = C / β := by field_simp
  have hg0 : 0 ≤ C / (β * Δ) := by positivity
  have hce : c * (C / β) ≤ c * (C ^ 2 / β) := by gcongr
  have hcf : 0 ≤ c * (C ^ 2 / β) := by positivity
  generalize C / (β * Δ) = g at *
  generalize C ^ 2 / β = f at *
  generalize C / β = e at *
  obtain ⟨hR1, hR2⟩ := abs_le.1 hR
  have hS0 : 0 ≤ (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by positivity
  have hS2 : |x₂ - y₂| ^ 2 ≤ (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by
    rw [sq_abs]; linarith [sq_nonneg (x₁ - y₁)]
  have hS1 : (x₁ - y₁) ^ 2 ≤ (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by linarith [sq_nonneg (x₂ - y₂)]
  have hD₁0 : c * (Δ * q) ≤ 1 + e - (x₁ ^ 2 + x₂ ^ 2) := by linarith
  have hD₂0 : 0 ≤ 1 + e - (y₁ ^ 2 + y₂ ^ 2) := by linarith
  have hD₁1 : 0 ≤ 1 + e - (x₁ ^ 2 + x₂ ^ 2) := le_trans (by positivity) hD₁0
  generalize hS : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = S at *
  generalize hD₁ : 1 + e - (x₁ ^ 2 + x₂ ^ 2) = D₁ at *
  generalize hD₂ : 1 + e - (y₁ ^ 2 + y₂ ^ 2) = D₂ at *
  rw [mul_add, mul_add]
  rcases lt_or_ge y₁ 0 with hneg | hpos
  · have b1 : |y₁| ≤ 11 / 10 := abs_le_of_sq_le_sq (by linarith [sq_nonneg y₂]) (by norm_num)
    have b2 : |y₂| ≤ 11 / 10 := abs_le_of_sq_le_sq (by linarith [sq_nonneg y₁]) (by norm_num)
    have b3 := (abs_le.1 b1).1
    have h1 : (1 / 2) ^ 2 ≤ (x₁ - y₁) ^ 2 := by gcongr; linarith
    have h2 : |R - y₁| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : Δ * |y₂| ≤ 1 / 100 * (11 / 10) := by gcongr
    have h4 : c * |R - y₁| ≤ 1 * 3 := mul_le_mul hc1 h2 (abs_nonneg _) (by norm_num)
    have h5 : c * (Δ * |y₂|) ≤ 1 * 1 :=
      mul_le_mul hc1 (by linarith) (by positivity) (by norm_num)
    linarith
  · have key : c * (Δ * |y₂|) ≤ 2 * D₁ + D₂ + 10 * S + 2 * (c * f) ∧
        c * y₂ ^ 2 ≤ 8 * D₁ + D₂ + 2 * S + 4 * (c * f) := by
      rcases le_or_gt |y₂| (Δ / 10) with hsm | hlg
      · have h1 : c * (Δ * |y₂|) ≤ D₂ := by have := hy2 hpos hsm; linarith
        have h2 : y₂ ^ 2 ≤ Δ * |y₂| := by
          rw [← sq_abs, sq]; gcongr; linarith
        have h3 : c * y₂ ^ 2 ≤ c * (Δ * |y₂|) := by gcongr
        constructor <;> linarith
      · obtain ⟨k1, k2⟩ := loss_large hc hc1 hΔ hq hq2 he0 hce hD₁0 hS0 rfl hS2 g hg0 hCd hsq
          hx2 hlg
        constructor <;> linarith
    obtain ⟨k1, k2⟩ := key
    have h1 := mul_le_mul_of_nonneg_left
      (loss_radial he0 hR1 hR2 he1 hpos hD₂.symm hD₂0) hc.le
    have hcD : c * D₂ ≤ 1 * D₂ := by gcongr
    linarith

/-- `ρ ^ β ≤ exp (β (ρ² - 1) / 2)`. -/
theorem rpow_half_le_exp {z β : ℝ} (hz : 0 ≤ z) (hβ : 0 ≤ β) :
    z ^ (β / 2) ≤ Real.exp (β / 2 * (z - 1)) := by
  have h : z ≤ Real.exp (z - 1) := by linarith [Real.add_one_le_exp (z - 1)]
  calc z ^ (β / 2) ≤ (Real.exp (z - 1)) ^ (β / 2) := Real.rpow_le_rpow hz h (by positivity)
    _ = _ := by rw [← Real.exp_mul, mul_comm]

theorem energy_bound {c C β Δ R q x₁ x₂ y₁ y₂ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hβ : 100 * C ≤ β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1 / 100) (hM : 1 ≤ β * Δ ^ 2)
    (hR : |R - 1| ≤ C / β)
    (hq : 0 ≤ q) (hq2 : q ≤ 2 * Δ)
    (hx : x₁ ^ 2 + x₂ ^ 2 ≤ 1 + C / β - c * (Δ * q)) (hx1 : 1 / 2 ≤ x₁)
    (hx2 : |x₂| ≤ q + C / (β * Δ))
    (hy : y₁ ^ 2 + y₂ ^ 2 ≤ 1 + C / β)
    (hy2 : 0 ≤ y₁ → |y₂| ≤ Δ / 10 → y₁ ^ 2 + y₂ ^ 2 ≤ 1 + C / β - c * (Δ * |y₂|)) :
    (((x₁ + y₁) / 2) ^ 2 + ((x₂ + y₂) / 2) ^ 2) ^ (β / 2) ≤
      Real.exp (C ^ 2) *
        Real.exp (-(c / 800) * (β * Δ * q + β * |R - y₁| + β * Δ * |y₂|)) := by
  have hβ0 : 0 < β := by linarith
  have h := loss_bound hc hc1 hC hβ hΔ hΔ1 hM hR hq hq2 hx hx1 hx2 hy hy2
  refine (rpow_half_le_exp (by positivity) hβ0.le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set D₁ := 1 + C / β - (x₁ ^ 2 + x₂ ^ 2) with hD₁
  set D₂ := 1 + C / β - (y₁ ^ 2 + y₂ ^ 2) with hD₂
  set S := (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 with hS
  have hD₁1 : 0 ≤ D₁ := by have : 0 ≤ c * (Δ * q) := by positivity
                           linarith
  have hD₂0 : 0 ≤ D₂ := by linarith
  have hS0 : 0 ≤ S := by positivity
  have e1 : β / 2 * (((x₁ + y₁) / 2) ^ 2 + ((x₂ + y₂) / 2) ^ 2 - 1)
      = C / 2 - β / 4 * (D₁ + D₂ + S / 2) := by
    rw [hD₁, hD₂, hS]; field_simp; ring
  rw [e1]
  have h' : c * (Δ * q + |R - y₁| + Δ * |y₂|) ≤ 100 * (D₁ + D₂ + S) + 100 * C ^ 2 / β := by
    have : c * (100 * (C ^ 2 / β)) ≤ 1 * (100 * (C ^ 2 / β)) := by gcongr
    have e2 : 100 * C ^ 2 / β = 100 * (C ^ 2 / β) := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h' hβ0.le
  have h5 : β * (100 * (D₁ + D₂ + S) + 100 * C ^ 2 / β) = 100 * (β * (D₁ + D₂ + S)) + 100 * C ^ 2 := by
    field_simp
  rw [h5] at h4
  have h6 : 0 ≤ β * D₁ := by positivity
  have h7 : 0 ≤ β * D₂ := by positivity
  have h8 : 0 ≤ β * S := by positivity
  have h9 : C ≤ C ^ 2 := by nlinarith
  linarith

end PlanarPacking
