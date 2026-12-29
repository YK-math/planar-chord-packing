module
public import PlanarPacking.LocalHyp

/-!
# Pointwise limits of the localized integrand
-/
@[expose] public section
namespace PlanarPacking
open Real Filter Topology

/-- `(1 + z / β) ^ (β / 2) → exp (z / 2)`. -/
theorem tendsto_one_add_rpow {β z : ℕ → ℝ} {z₀ : ℝ} (hβ : Tendsto β atTop atTop)
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => (1 + z n / β n) ^ (β n / 2)) atTop (𝓝 (exp (z₀ / 2))) := by
  have h0 : Tendsto (fun n => z n / β n) atTop (𝓝 0) := hz.div_atTop hβ
  have h1 : Tendsto (fun n => 1 + z n / β n) atTop (𝓝 1) := by simpa using h0.const_add 1
  have hpos : ∀ᶠ n in atTop, 1 / 2 < 1 + z n / β n := h1.eventually (lt_mem_nhds (by norm_num))
  have hβp : ∀ᶠ n in atTop, 0 < β n := hβ.eventually_gt_atTop 0
  have hlog : Tendsto (fun n => log (1 + z n / β n) * (β n / 2)) atTop (𝓝 (z₀ / 2)) := by
    have hlow : Tendsto (fun n => z n / 2 / (1 + z n / β n)) atTop (𝓝 (z₀ / 2)) := by
      have h : Tendsto (fun n => z n / 2 / (1 + z n / β n)) atTop (𝓝 (z₀ / 2 / 1)) :=
        (hz.div_const 2).div h1 one_ne_zero
      rwa [div_one] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (hz.div_const 2) ?_ ?_
    · filter_upwards [hpos, hβp] with n hn hb
      have h := one_sub_inv_le_log_of_pos (x := 1 + z n / β n) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ β n / 2)
      refine le_trans (le_of_eq ?_) h2
      have hne : 1 + z n / β n ≠ 0 := by linarith
      have hb' := hb.ne'
      have e : 1 - (1 + z n / β n)⁻¹ = z n / β n / (1 + z n / β n) := by
        rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne]; ring
      rw [e]
      generalize 1 + z n / β n = y at *
      field_simp
    · filter_upwards [hpos, hβp] with n hn hb
      have h := log_le_sub_one_of_pos (x := 1 + z n / β n) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ β n / 2)
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
  refine ((continuous_exp.tendsto _).comp hlog).congr' ?_
  filter_upwards [hpos] with n hn
  rw [Function.comp_apply, rpow_def_of_pos (by linarith)]

/-- `sin (c Δ) / Δ → c`. -/
theorem tendsto_sin_div {Δ c : ℕ → ℝ} {c₀ : ℝ} (hΔ : Tendsto Δ atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => sin (c n * Δ n) / Δ n) atTop (𝓝 c₀ ) ∨ ∃ᶠ n in atTop, Δ n = 0 := by
  by_cases hf : ∃ᶠ n in atTop, Δ n = 0
  · exact Or.inr hf
  left
  have hne : ∀ᶠ n in atTop, Δ n ≠ 0 := by simpa [Filter.Frequently] using hf
  have h1 : Tendsto (fun n => c n * Δ n) atTop (𝓝 0) := by simpa using hc.mul hΔ
  have h2 : Tendsto (fun n => sinc (c n * Δ n) * c n) atTop (𝓝 c₀) := by
    have := ((continuous_sinc.tendsto 0).comp h1).mul hc
    simpa using this
  refine h2.congr' ?_
  filter_upwards [hne] with n hn
  by_cases h : c n = 0
  · simp [h]
  · rw [sinc_of_ne_zero (mul_ne_zero h hn)]; field_simp

/-- A sequence of admissible frames whose spacing tends to zero and whose separation parameter
`β Δ²` tends to infinity, with converging group parameters. -/
structure Frames (B a : ℝ) (β Δ b s t : ℕ → ℝ) (b₀ s₀ t₀ : ℝ) (K : ℕ → Set (ℝ × ℝ)) : Prop where
  adm : ∀ n, Admissible B a (β n) (Δ n) (b n) (s n) (t n)
  hyp : ∀ n, LocalHyp B a (β n) (Δ n) (b n) (s n) (t n) (K n)
  hΔ : Tendsto Δ atTop (𝓝 0)
  hM : Tendsto (fun n => β n * Δ n ^ 2) atTop atTop
  hb : Tendsto b atTop (𝓝 b₀)
  hs : Tendsto s atTop (𝓝 s₀)
  ht : Tendsto t atTop (𝓝 t₀)

namespace Frames
variable {B a : ℝ} {β Δ b s t : ℕ → ℝ} {b₀ s₀ t₀ : ℝ} {K : ℕ → Set (ℝ × ℝ)}
  (F : Frames B a β Δ b s t b₀ s₀ t₀ K)
include F

theorem reflect : Frames B a β Δ b (fun n => -s n) t b₀ (-s₀) t₀
    (fun n => (fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K n) :=
  ⟨fun n => (F.adm n).reflect, fun n => (F.hyp n).reflect, F.hΔ, F.hM, F.hb, F.hs.neg, F.ht⟩

theorem hβ : Tendsto β atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) F.hM
  have h := F.adm n
  have h1 := h.hΔ; have h2 := h.hΔ1; have h3 := h.pos
  calc β n * Δ n ^ 2 ≤ β n * 1 ^ 2 := by gcongr; linarith
    _ = β n := by ring

theorem hsin {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => sin (c n * Δ n) / Δ n) atTop (𝓝 c₀) := by
  rcases tendsto_sin_div F.hΔ hc with h | h
  · exact h
  · obtain ⟨n, hn⟩ := h.exists
    exact absurd hn (F.adm n).hΔ.ne'

theorem hcos {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => cos (c n * Δ n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => c n * Δ n) atTop (𝓝 0) := by simpa using hc.mul F.hΔ
  have h2 : Tendsto (fun n => cos (c n * Δ n)) atTop (𝓝 (cos 0)) :=
    (continuous_cos.tendsto 0).comp h1
  rwa [cos_zero] at h2

/-- The general point used below: `(R - A / β, V / (β Δ))` with bounded `A` and `V`. -/
theorem hker {A V A' V' : ℕ → ℝ} {A₀ V₀ A₀' V₀' : ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (hA' : Tendsto A' atTop (𝓝 A₀')) (hV' : Tendsto V' atTop (𝓝 V₀')) :
    Tendsto (fun n => ker (β n) (1 + b n / β n - A n / β n, V n / (β n * Δ n))
      (1 + b n / β n - A' n / β n, V' n / (β n * Δ n))) atTop
      (𝓝 (exp (b₀ - (A₀ + A₀') / 2))) := by
  let P : ℕ → ℝ := fun n => b n - (A n + A' n) / 2
  let Q : ℕ → ℝ := fun n => (V n + V' n) / 2
  have hP : Tendsto P atTop (𝓝 (b₀ - (A₀ + A₀') / 2)) := F.hb.sub ((hA.add hA').div_const 2)
  have hQ : Tendsto Q atTop (𝓝 ((V₀ + V₀') / 2)) := (hV.add hV').div_const 2
  have hz : Tendsto (fun n => 2 * P n + P n ^ 2 / β n + Q n ^ 2 / (β n * Δ n ^ 2)) atTop
      (𝓝 (2 * (b₀ - (A₀ + A₀') / 2) + 0 + 0)) :=
    ((hP.const_mul 2).add ((hP.pow 2).div_atTop F.hβ)).add ((hQ.pow 2).div_atTop F.hM)
  have h := tendsto_one_add_rpow F.hβ hz
  convert h using 2 with n
  · have h1 := (F.adm n).pos.ne'
    have h2 := (F.adm n).hΔ.ne'
    simp only [ker, P, Q]
    congr 1
    field_simp
    ring
  · congr 1; ring

/-- Eventually `x + small ≤ y` if this holds strictly in the limit. -/
theorem own_iff {A V : ℕ → ℝ} (n : ℕ) :
    Own a (β n) (Δ n) (b n) (s n) (t n) (1 + b n / β n - A n / β n, V n / (β n * Δ n)) ↔
      V n * (sin ((a - s n) * Δ n) / Δ n) ≤ A n * cos ((a - s n) * Δ n) ∧
      V n * (sin ((-a - s n) * Δ n) / Δ n) ≤ A n * cos ((-a - s n) * Δ n) ∧
      V n * (sin (-s n * Δ n) / Δ n) + t n ≤ A n * cos (-s n * Δ n) := by
  have h1 := (F.adm n).pos
  have h2 := (F.adm n).hΔ
  have key : ∀ S C T : ℝ, (1 + b n / β n - A n / β n) * C + V n / (β n * Δ n) * S ≤
      (1 + b n / β n) * C - T / β n ↔ V n * (S / Δ n) + T ≤ A n * C := by
    intro S C T
    rw [← sub_nonneg, ← sub_nonneg (b := V n * (S / Δ n) + T)]
    have e : (1 + b n / β n) * C - T / β n - ((1 + b n / β n - A n / β n) * C +
        V n / (β n * Δ n) * S) = (A n * C - (V n * (S / Δ n) + T)) / β n := by
      field_simp; ring
    rw [e, div_nonneg_iff]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith [h.2]
    · exact fun h => Or.inl ⟨h, h1.le⟩
  have k1 := key (sin ((a - s n) * Δ n)) (cos ((a - s n) * Δ n)) 0
  have k2 := key (sin ((-a - s n) * Δ n)) (cos ((-a - s n) * Δ n)) 0
  have k3 := key (sin (-s n * Δ n)) (cos (-s n * Δ n)) (t n)
  simp only [zero_div, sub_zero, add_zero] at k1 k2
  exact and_congr k1 (and_congr k2 k3)

/-- Membership in the polygon near the vertex is decided by the group alone. -/
theorem mem_iff {A V : ℕ → ℝ} {A₀ V₀ : ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hV : Tendsto V atTop (𝓝 V₀)) :
    ∀ᶠ n in atTop, ((1 + b n / β n - A n / β n, V n / (β n * Δ n)) ∈ K n ↔
      Own a (β n) (Δ n) (b n) (s n) (t n) (1 + b n / β n - A n / β n, V n / (β n * Δ n))) := by
  have h1 : Tendsto (fun n => 1 + b n / β n - A n / β n) atTop (𝓝 (1 + 0 - 0)) :=
    ((F.hb.div_atTop F.hβ).const_add 1).sub (hA.div_atTop F.hβ)
  have h2 : Tendsto (fun n => |V n / (β n * Δ n ^ 2)|) atTop (𝓝 |0|) :=
    (hV.div_atTop F.hM).abs
  filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 + 0 - 0)),
    h2.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1 / 10))] with n hn1 hn2
  refine ⟨(F.hyp n).own _, fun h => (F.hyp n).mem _ h hn1.le ?_⟩
  have hΔ := (F.adm n).hΔ
  have hb := (F.adm n).pos
  have e : V n / (β n * Δ n) = V n / (β n * Δ n ^ 2) * Δ n := by field_simp
  change |V n / (β n * Δ n)| ≤ Δ n / 10
  rw [e, abs_mul, abs_of_pos hΔ]
  calc _ ≤ 1 / 10 * Δ n := by gcongr
    _ = _ := by ring

theorem mem_of_lt {A V : ℕ → ℝ} {A₀ V₀ : ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (h1 : V₀ * (a - s₀) < A₀) (h2 : V₀ * (-a - s₀) < A₀)
    (h3 : V₀ * (-s₀) + t₀ < A₀) :
    ∀ᶠ n in atTop, (1 + b n / β n - A n / β n, V n / (β n * Δ n)) ∈ K n := by
  have c1 : Tendsto (fun n => a - s n) atTop (𝓝 (a - s₀)) := F.hs.const_sub a
  have c2 : Tendsto (fun n => -a - s n) atTop (𝓝 (-a - s₀)) := F.hs.const_sub (-a)
  have c3 := F.hs.neg
  have l1 := (hV.mul (F.hsin c1)).eventually_lt (hA.mul (F.hcos c1)) (by simpa using h1)
  have l2 := (hV.mul (F.hsin c2)).eventually_lt (hA.mul (F.hcos c2)) (by simpa using h2)
  have l3 := ((hV.mul (F.hsin c3)).add F.ht).eventually_lt (hA.mul (F.hcos c3)) (by simpa using h3)
  filter_upwards [F.mem_iff hA hV, l1, l2, l3] with n hn a1 a2 a3
  exact hn.2 ((F.own_iff n).2 ⟨a1.le, a2.le, a3.le⟩)

theorem notMem_of_lt {A V : ℕ → ℝ} {A₀ V₀ : ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (h : A₀ < V₀ * (a - s₀) ∨ A₀ < V₀ * (-a - s₀) ∨
      A₀ < V₀ * (-s₀) + t₀) :
    ∀ᶠ n in atTop, (1 + b n / β n - A n / β n, V n / (β n * Δ n)) ∉ K n := by
  have c1 : Tendsto (fun n => a - s n) atTop (𝓝 (a - s₀)) := F.hs.const_sub a
  have c2 : Tendsto (fun n => -a - s n) atTop (𝓝 (-a - s₀)) := F.hs.const_sub (-a)
  have c3 := F.hs.neg
  rcases h with h | h | h
  · filter_upwards [(hA.mul (F.hcos c1)).eventually_lt (hV.mul (F.hsin c1)) (by simpa using h)]
      with n hn hK
    exact absurd ((F.own_iff n).1 ((F.hyp n).own _ hK)).1 (not_le.2 hn)
  · filter_upwards [(hA.mul (F.hcos c2)).eventually_lt (hV.mul (F.hsin c2)) (by simpa using h)]
      with n hn hK
    exact absurd ((F.own_iff n).1 ((F.hyp n).own _ hK)).2.1 (not_le.2 hn)
  · filter_upwards [(hA.mul (F.hcos c3)).eventually_lt ((hV.mul (F.hsin c3)).add F.ht)
      (by simpa using h)] with n hn hK
    exact absurd ((F.own_iff n).1 ((F.hyp n).own _ hK)).2.2 (not_le.2 hn)

end Frames
end PlanarPacking
