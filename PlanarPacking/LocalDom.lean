module
public import PlanarPacking.LocalHyp

/-!
# The localized integrand and its integrable majorant
-/
@[expose] public section
namespace PlanarPacking
open Real MeasureTheory

/-- The localized integrand; `p = (ω, v, u)` with `ω` the coordinate along the edge. -/
noncomputable def integrand (β Δ R τ κ : ℝ) (K : Set (ℝ × ℝ)) (p : ℝ × ℝ × ℝ) : ℝ :=
  Set.indicator {p : ℝ × ℝ × ℝ | edgePt R τ κ (p.1 / (β * Δ)) ∈ K ∧ locPt β Δ R p.2.1 p.2.2 ∈ K}
    (fun p => ker β (edgePt R τ κ (p.1 / (β * Δ))) (locPt β Δ R p.2.1 p.2.2)) p

/-- The majorant. -/
noncomputable def major (B : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  exp (domC B ^ 2) * (exp (-(1 / 51200) * |p.1|) *
    (exp (-(1 / 51200) * |p.2.1|) * exp (-(1 / 51200) * |p.2.2|)))

theorem integrable_exp_abs {k : ℝ} (hk : 0 < k) : Integrable fun x : ℝ => exp (-k * |x|) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hk 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (Set.mem_Iic.1 hx)]; congr 1; ring
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.1 hx)]

theorem integrable_major (B : ℝ) : Integrable (major B) := by
  have h := integrable_exp_abs (k := 1 / 51200) (by norm_num)
  exact (h.mul_prod (h.mul_prod h)).const_mul _

theorem integrand_nonneg (β Δ R τ κ : ℝ) (K : Set (ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    0 ≤ integrand β Δ R τ κ K p := by
  refine Set.indicator_nonneg (fun p _ => ?_) p
  unfold ker; positivity

theorem measurable_integrand (β Δ R τ κ : ℝ) {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) :
    Measurable (integrand β Δ R τ κ K) := by
  have h1 : Measurable fun p : ℝ × ℝ × ℝ => edgePt R τ κ (p.1 / (β * Δ)) := by
    unfold edgePt; fun_prop
  have h2 : Measurable fun p : ℝ × ℝ × ℝ => locPt β Δ R p.2.1 p.2.2 := by
    unfold locPt; fun_prop
  refine Measurable.indicator ?_ ((h1 hK).inter (h2 hK))
  unfold ker
  fun_prop

variable {B a β Δ b s t : ℝ}

/-- The common part of the two dominations. -/
theorem dom_aux (h : Admissible B a β Δ b s t) {K : Set (ℝ × ℝ)}
    (hK : LocalHyp B a β Δ b s t K) {ω v u q : ℝ} {x : ℝ × ℝ}
    (hy : locPt β Δ (1 + b / β) v u ∈ K)
    (hqω : |ω| ≤ β * Δ * q) (hq : 0 ≤ q) (hq2 : q ≤ 2 * Δ)
    (hx : x.1 ^ 2 + x.2 ^ 2 ≤ 1 + domC B / β - 1 / 64 * (Δ * q)) (hx1 : 1 / 2 ≤ x.1)
    (hx2 : |x.2| ≤ q + domC B / (β * Δ)) :
    ker β x (locPt β Δ (1 + b / β) v u) ≤ major B (ω, v, u) := by
  have hβ := h.pos
  have hΔ := h.hΔ
  have hB := h.hB
  have hC : 1 ≤ domC B := by unfold domC; linarith
  have hCβ : 3 * B / β ≤ domC B / β := by gcongr; unfold domC; linarith
  have hBC : B / β ≤ domC B / β := by gcongr; unfold domC; linarith
  have hysq := (hK.norm _ hy).trans h.sq_le
  have hown := hK.own _ hy
  have e := energy_bound (c := 1 / 64) (C := domC B) (β := β) (Δ := Δ) (R := 1 + b / β) (q := q)
    (x₁ := x.1) (x₂ := x.2) (y₁ := (locPt β Δ (1 + b / β) v u).1)
    (y₂ := (locPt β Δ (1 + b / β) v u).2) (by norm_num) (by norm_num) hC
    (by have := h.hβ; unfold domC; linarith) hΔ h.hΔ1 (by linarith [h.hM])
    (h.R_bd.trans hBC) hq hq2 hx hx1 hx2 (by linarith)
    (fun k1 k2 => by have := h.loss hown k1 k2; have := h.Rsq_le; have := h.sq_le; linarith)
  refine e.trans ?_
  unfold major
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have e1 : β * |1 + b / β - (locPt β Δ (1 + b / β) v u).1| = |u| := by
    simp only [locPt]
    rw [show 1 + b / β - (1 + b / β - u / β) = u / β by ring, abs_div, abs_of_pos hβ]
    field_simp
  have e2 : β * Δ * |(locPt β Δ (1 + b / β) v u).2| = |v| := by
    simp only [locPt]
    rw [abs_div, abs_of_pos (by positivity : 0 < β * Δ)]
    field_simp
  rw [e1, e2]
  linarith

theorem dom_right (h : Admissible B a β Δ b s t) {K : Set (ℝ × ℝ)}
    (hK : LocalHyp B a β Δ b s t K) (p : ℝ × ℝ × ℝ) :
    integrand β Δ (1 + b / β) 0 ((a - s) * Δ) K p ≤ major B p := by
  refine Set.indicator_le' (fun p hp => ?_) (fun p _ => ?_) p
  · obtain ⟨hx, hy⟩ := hp
    obtain ⟨k1, k2, k3, k4⟩ := h.outer hK hx
    have hβ := h.pos
    have hΔ := h.hΔ
    have hB := h.hB
    have hCβ : 3 * B / β ≤ domC B / β := by gcongr; unfold domC; linarith
    refine dom_aux h hK (q := p.1 / (β * Δ)) hy (le_of_eq ?_) k1 k2 ?_ k4 ?_
    · have : 0 ≤ p.1 := by
        have := mul_nonneg k1 (by positivity : 0 ≤ β * Δ)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      rw [abs_of_nonneg this]; field_simp
    · have := h.Rsq_le; have := h.sq_le; linarith
    · have e : (edgePt (1 + b / β) 0 ((a - s) * Δ) (p.1 / (β * Δ))).2 =
          p.1 / (β * Δ) * cos ((a - s) * Δ) := by simp [edgePt]
      have hc : 0 ≤ domC B / (β * Δ) := by
        have : 0 ≤ domC B := by unfold domC; linarith
        positivity
      rw [e, abs_mul, abs_of_nonneg k1]
      have := mul_le_mul_of_nonneg_left (abs_cos_le_one ((a - s) * Δ)) k1
      linarith
  · unfold major; positivity

theorem dom_central (h : Admissible B a β Δ b s t) {K : Set (ℝ × ℝ)}
    (hK : LocalHyp B a β Δ b s t K) (p : ℝ × ℝ × ℝ) :
    integrand β Δ (1 + b / β) (t / β) (-s * Δ) K p ≤ major B p := by
  refine Set.indicator_le' (fun p hp => ?_) (fun p _ => ?_) p
  · obtain ⟨hx, hy⟩ := hp
    have k := h.central hK hx
    have hβ := h.pos
    have hΔ := h.hΔ
    have hB := h.hB
    have ht := h.ht
    have hbd : |p.1 / (β * Δ)| ≤ 2 * Δ := by
      refine k.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := h.hM
      linarith
    have hk : Δ * |p.1 / (β * Δ)| ≤ 5 / β := by
      calc Δ * |p.1 / (β * Δ)| ≤ Δ * (5 / (β * Δ)) := by gcongr
        _ = _ := by field_simp
    have htβ : t / β ≤ 2 / β := by gcongr; exact h.ht2
    have htβ0 : 0 ≤ t / β := by positivity
    have h2β : 2 / β ≤ 1 / 100 := by
      rw [div_le_iff₀ hβ]; have := h.hβ; linarith
    refine dom_aux h hK (q := |p.1 / (β * Δ)|) hy (le_of_eq ?_) (abs_nonneg _) hbd ?_ ?_ ?_
    · rw [abs_div, abs_of_pos (by positivity : 0 < β * Δ)]; field_simp
    · have := hK.norm _ hx; have := h.sq_le
      have e : domC B / β = 3 * B / β + 5 / β := by unfold domC; ring
      rw [e]
      have : 0 ≤ 5 / β := by positivity
      linarith
    · have h1 : t / β * cos (-s * Δ) ≤ t / β * 1 := by gcongr; exact cos_le_one _
      have h2 : p.1 / (β * Δ) * sin (-s * Δ) ≤ |p.1 / (β * Δ)| * 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; gcongr; exact abs_sin_le_one _
      have := h.R_lo
      have := h.hΔ1
      simp only [edgePt]
      linarith
    · have h1 : |t / β * sin (-s * Δ)| ≤ t / β * 1 := by
        rw [abs_mul, abs_of_nonneg htβ0]; gcongr; exact abs_sin_le_one _
      have h2 : |p.1 / (β * Δ) * cos (-s * Δ)| ≤ |p.1 / (β * Δ)| * 1 := by
        rw [abs_mul]; gcongr; exact abs_cos_le_one _
      have e : 2 / β ≤ domC B / (β * Δ) := by
        have h3 : (0 : ℝ) ≤ domC B := by unfold domC; linarith
        calc 2 / β ≤ domC B / β := by gcongr; unfold domC; linarith
          _ ≤ _ := by
            gcongr
            exact mul_le_of_le_one_right hβ.le (by linarith [h.hΔ1])
      simp only [edgePt, neg_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      simp only [neg_mul] at h1 h2
      linarith
  · unfold major; positivity

end PlanarPacking
