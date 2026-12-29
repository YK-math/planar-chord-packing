module
public import PlanarPacking.Coord

/-!
# The edge masses of the polygon of a word
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

/-- The polygon of a word, as a subset of the Euclidean plane. -/
noncomputable def bodyPl (β Δ : ℝ) (m : ℕ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) : Set Plane :=
  poly (fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ)) (fun j => hval β Δ W X (j : ℕ))

/-- The normalised masses of the left, central and right edges of the group `(k, i)`; a group of
two normals has no central edge and its middle entry is a dummy. -/
noncomputable def mass (p β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ)
    (i : Fin 3) : Fin 3 → ℝ :=
  ![((1 + X k i 0 / β) * cos ((-hsp W k i - X k i 1) * Δ)) ^ (1 - p) *
      ∫ z, integrand β Δ (1 + X k i 0 / β) 0 ((-hsp W k i - X k i 1) * Δ)
        (frameBody β Δ W X k i) z,
    if kind (W k) i then
      ((1 + X k i 0 / β) * cos (-X k i 1 * Δ) - X k i 2 / β) ^ (1 - p) *
        ∫ z, integrand β Δ (1 + X k i 0 / β) (X k i 2 / β) (-X k i 1 * Δ)
          (frameBody β Δ W X k i) z
    else X k i 2 + 1,
    ((1 + X k i 0 / β) * cos ((hsp W k i - X k i 1) * Δ)) ^ (1 - p) *
      ∫ z, integrand β Δ (1 + X k i 0 / β) 0 ((hsp W k i - X k i 1) * Δ)
        (frameBody β Δ W X k i) z]

/-- The common factor of the masses. -/
noncomputable def massUnit (β Δ : ℝ) : ℝ := 2 * 2 ^ β * (β ^ 3 * Δ ^ 2)⁻¹

theorem reflect_ker (β R τ κ : ℝ) (w : ℝ) (y : ℝ × ℝ) :
    ker β (edgePt R τ (-κ) w) y = ker β (edgePt R τ κ (-w)) (y.1, -y.2) := by
  simp only [ker, edgePt, cos_neg, sin_neg]
  congr 1
  ring

/-- The reflected edge integral. -/
theorem integrand_reflect (β Δ R τ κ : ℝ) (K : Set (ℝ × ℝ)) (ω v u : ℝ) :
    integrand β Δ R τ (-κ) K (ω, v, u) =
      integrand β Δ R τ κ ((fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K) (-ω, -v, u) := by
  have e1 : edgePt R τ (-κ) (ω / (β * Δ)) =
      ((edgePt R τ κ (-ω / (β * Δ))).1, -(edgePt R τ κ (-ω / (β * Δ))).2) := by
    rw [edgePt_reflect]; congr 1; ring
  have e2 : locPt β Δ R v u = ((locPt β Δ R (-v) u).1, -(locPt β Δ R (-v) u).2) := by
    simp only [locPt]; ext <;> simp; ring
  have h1 : edgePt R τ (-κ) (ω / (β * Δ)) ∈ K ↔
      edgePt R τ κ (-ω / (β * Δ)) ∈ (fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K := by rw [e1]; rfl
  have h2 : locPt β Δ R v u ∈ K ↔
      locPt β Δ R (-v) u ∈ (fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K := by
    conv_lhs => rw [e2]
    rfl
  by_cases h : edgePt R τ (-κ) (ω / (β * Δ)) ∈ K ∧ locPt β Δ R v u ∈ K
  · rw [integrand_of_mem h.1 h.2, integrand_of_mem (h1.1 h.1) (h2.1 h.2), e1, e2]
    simp only [ker]
    congr 1
    ring
  · rw [integrand_of_not h, integrand_of_not fun hh => h ⟨h1.2 hh.1, h2.2 hh.2⟩]

theorem integral_reflect (β Δ R τ κ : ℝ) (K : Set (ℝ × ℝ)) :
    ∫ z, integrand β Δ R τ (-κ) K z =
      ∫ z, integrand β Δ R τ κ ((fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K) z := by
  have h1 : MeasurePreserving (fun z : ℝ × ℝ × ℝ => ((-z.1, -z.2.1, z.2.2) : ℝ × ℝ × ℝ)) :=
    (measurePreserving_neg volume).prod
      ((measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume))
  have h2 : MeasurableEmbedding (fun z : ℝ × ℝ × ℝ => ((-z.1, -z.2.1, z.2.2) : ℝ × ℝ × ℝ)) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.prodMap
      ((MeasurableEquiv.neg ℝ).measurableEmbedding.prodMap MeasurableEmbedding.id)
  rw [← h1.integral_comp h2
    (integrand β Δ R τ κ ((fun y : ℝ × ℝ => (y.1, -y.2)) ⁻¹' K))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact integrand_reflect β Δ R τ κ K z.1 z.2.1 z.2.2

theorem major_reflect (B ω v u : ℝ) : major B (-ω, -v, u) = major B (ω, v, u) := by
  simp [major]

theorem dom_left {B a β Δ b s t : ℝ} (h : Admissible B a β Δ b s t) {K : Set (ℝ × ℝ)}
    (hK : LocalHyp B a β Δ b s t K) (z : ℝ × ℝ × ℝ) :
    integrand β Δ (1 + b / β) 0 ((-a - s) * Δ) K z ≤ major B z := by
  obtain ⟨ω, v, u⟩ := z
  rw [show (-a - s) * Δ = -((a - -s) * Δ) by ring, integrand_reflect, ← major_reflect]
  exact dom_right h.reflect hK.reflect _

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

theorem hval_pos (j : ℤ) : 0 < hval β Δ W X j := by
  have h1 := S.hval_lower j
  have h2 := S.invβ
  have h3 := (S.adm 0 0).pos
  have h4 : Δ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ S.Δpos.le S.hΔ1 2
  have h5 : (B + 2) / β ≤ (4 * B + 5) / β :=
    div_le_div_of_nonneg_right (by linarith [S.hB]) h3.le
  linarith

theorem mem_bodyPl {y : ℝ × ℝ} : toPl y ∈ bodyPl β Δ m W X ↔ y ∈ body β Δ W X := by
  constructor
  · intro h j
    have hm := S.hm
    have h1 : 0 ≤ j % (16 * m) := Int.emod_nonneg _ (by omega)
    have h2 : j % (16 * m) < 16 * m := Int.emod_lt_of_pos _ (by omega)
    have h3 := h ⟨(j % (16 * m)).toNat, by omega⟩
    have h4 : (((j % (16 * m)).toNat : ℕ) : ℤ) = j % (16 * m) := Int.toNat_of_nonneg h1
    have h5 : j = j % (16 * m) + 8 * m * (2 * (j / (16 * m))) := by
      have := Int.emod_add_mul_ediv j (16 * m)
      linarith
    simp only [inner_toPl, h4] at h3
    have h6 : (((j % (16 * m)).toNat : ℕ) : ℝ) = ((j % (16 * m) : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h4
    rw [h6] at h3
    have h7 : (j : ℝ) * Δ = ((j % (16 * m) : ℤ) : ℝ) * Δ + (j / (16 * m) : ℤ) * (2 * π) := by
      rw [← S.hΔ]
      conv_lhs => rw [h5]
      push_cast; ring
    rw [h7, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    conv_rhs => rw [h5]
    rw [S.hval_period_int]
    exact h3
  · intro h j
    simp only [inner_toPl]
    have := h ((j : ℕ) : ℤ)
    simpa using this

theorem neg_mem_body {y : ℝ × ℝ} (h : y ∈ body β Δ W X) : -y ∈ body β Δ W X := by
  intro j
  have h1 := h (j + 8 * m)
  have h2 : ((j + 8 * m : ℤ) : ℝ) * Δ = j * Δ + π := by rw [← S.hΔ]; push_cast; ring
  rw [S.hval_period, h2, cos_add_pi, sin_add_pi] at h1
  simp only [Prod.fst_neg, Prod.snd_neg]
  linarith

theorem mem_frame {k : ℤ} {i : Fin 3} {y : ℝ × ℝ} :
    toPl (rot ((ctr W k i + X k i 1) * Δ) (-y)) ∈ bodyPl β Δ m W X ↔
      y ∈ frameBody β Δ W X k i := by
  have e : rot ((ctr W k i + X k i 1) * Δ) (-y) = -rot ((ctr W k i + X k i 1) * Δ) y := by
    ext <;> simp [rot] <;> ring
  rw [S.mem_bodyPl, mem_frameBody, e]
  exact ⟨fun h => by simpa using S.neg_mem_body h, S.neg_mem_body⟩

theorem mem_frame' {k : ℤ} {i : Fin 3} {y : ℝ × ℝ} :
    toPl (rot ((ctr W k i + X k i 1) * Δ) y) ∈ bodyPl β Δ m W X ↔
      y ∈ frameBody β Δ W X k i := by
  rw [S.mem_bodyPl, mem_frameBody]

theorem potential_eq (k : ℤ) (i : Fin 3) (x : ℝ × ℝ) :
    potential (β + 3) (bodyPl β Δ m W X) (toPl (rot ((ctr W k i + X k i 1) * Δ) x)) =
      ENNReal.ofReal (2 ^ β) * ∫⁻ y in frameBody β Δ W X k i, ENNReal.ofReal (ker β x y) := by
  rw [potential, lintegral_frame ((ctr W k i + X k i 1) * Δ)]
  have e : (fun y => toPl (rot ((ctr W k i + X k i 1) * Δ) (-y))) ⁻¹' bodyPl β Δ m W X =
      frameBody β Δ W X k i := by ext y; exact S.mem_frame
  rw [e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← rpow_sqrt_ker, norm_toPl_sub]
  congr 2
  · congr 1
    simp only [rot, Prod.fst_neg, Prod.snd_neg]
    linear_combination ((x.1 + y.1) ^ 2 + (x.2 + y.2) ^ 2) *
      sin_sq_add_cos_sq ((ctr W k i + X k i 1) * Δ)
  · ring

/-- The mass of one edge. -/
theorem edge_mass (p : ℝ) (k : ℤ) (i : Fin 3) (j : Fin (16 * m)) (r τ : ℝ)
    (hj : ((j : ℕ) : ℝ) = ctr W k i + r)
    (hh : hval β Δ W X (j : ℕ) = (1 + X k i 0 / β) * cos ((r - X k i 1) * Δ) - τ)
    (hd : ∀ z, integrand β Δ (1 + X k i 0 / β) τ ((r - X k i 1) * Δ) (frameBody β Δ W X k i) z ≤
      major B z) :
    (∫⁻ y in edge (fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ))
        (fun j => hval β Δ W X (j : ℕ)) j,
      ENNReal.ofReal (hval β Δ W X (j : ℕ) ^ (1 - p)) *
        (2 * potential (β + 3) (bodyPl β Δ m W X) y) ∂μH[1]) =
      ENNReal.ofReal (massUnit β Δ * (((1 + X k i 0 / β) * cos ((r - X k i 1) * Δ) - τ) ^ (1 - p) *
        ∫ z, integrand β Δ (1 + X k i 0 / β) τ ((r - X k i 1) * Δ) (frameBody β Δ W X k i) z)) := by
  have hβ := (S.adm 0 0).pos
  have hpos := S.hval_pos (j : ℕ)
  have hK := (S.localHyp k i).meas
  have e1 : edge (fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ))
      (fun j => hval β Δ W X (j : ℕ)) j = {y | y ∈ bodyPl β Δ m W X ∧
        ⟪y, dir ((ctr W k i + X k i 1) * Δ + (r - X k i 1) * Δ)⟫ =
          (1 + X k i 0 / β) * cos ((r - X k i 1) * Δ) - τ} := by
    have : (ctr W k i + X k i 1) * Δ + (r - X k i 1) * Δ = ((j : ℕ) : ℝ) * Δ := by
      rw [hj]; ring
    rw [this, ← hh]
    rfl
  have hP : MeasurableSet (bodyPl β Δ m W X) := isClosed_poly.measurableSet
  rw [e1, lintegral_edge _ _ _ _ hP]
  have e2 : (fun w => toPl (rot ((ctr W k i + X k i 1) * Δ)
      (edgePt (1 + X k i 0 / β) τ ((r - X k i 1) * Δ) w))) ⁻¹' bodyPl β Δ m W X =
      edgePt (1 + X k i 0 / β) τ ((r - X k i 1) * Δ) ⁻¹' frameBody β Δ W X k i := by
    ext w; exact S.mem_frame'
  rw [e2]
  simp_rw [S.potential_eq k i]
  rw [← hh]
  set c := ENNReal.ofReal (hval β Δ W X (j : ℕ) ^ (1 - p)) with hc
  have e3 : ∀ I : ℝ≥0∞, c * (2 * (ENNReal.ofReal (2 ^ β) * I)) =
      c * (2 * ENNReal.ofReal (2 ^ β)) * I := fun I => by ring
  simp_rw [e3]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)),
    lintegral_edge_body hβ S.Δpos hK hd,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [massUnit]; ring

/-- Every edge mass is one of the normalised masses. -/
theorem exists_mass (p : ℝ) (j : Fin (16 * m)) : ∃ k i c,
    (∫⁻ y in edge (fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ))
        (fun j => hval β Δ W X (j : ℕ)) j,
      ENNReal.ofReal (hval β Δ W X (j : ℕ) ^ (1 - p)) *
        (2 * potential (β + 3) (bodyPl β Δ m W X) y) ∂μH[1]) =
      ENNReal.ofReal (massUnit β Δ * mass p β Δ W X k i c) := by
  obtain ⟨k, i, r, hr, hj⟩ := exists_group W (j : ℕ)
  have hj' : ((j : ℕ) : ℝ) = ctr W k i + (r - hsp W k i) := by
    have := ctr_add W k i r
    rw [← hj] at this
    push_cast at this
    rw [this]; ring
  have hv : hval β Δ W X (j : ℕ) = height β Δ (X k i) (r - hsp W k i) := by
    rw [hj, hval_group β Δ W X k i r hr, size_eq, hsp]
  have hr' : (r : ℝ) + 1 ≤ 2 * hsp W k i + 1 := by
    rw [← size_hsp]; exact_mod_cast hr
  have A := S.adm k i
  have L := S.localHyp k i
  have ha := hsp_cases W k i
  have hcase : (r : ℝ) - hsp W k i = -hsp W k i ∨ ((r : ℝ) - hsp W k i = 0 ∧ kind (W k) i = true) ∨
      (r : ℝ) - hsp W k i = hsp W k i := by
    have hs3 : groupSize (W k) i = if kind (W k) i then 3 else 2 := groupSize_eq _ _
    unfold hsp
    generalize kind (W k) i = κ at *
    rw [hs3] at hr
    cases κ
    · have : r < 2 := by simpa using hr
      interval_cases r <;> norm_num [halfSpan]
    · have : r < 3 := by simpa using hr
      interval_cases r <;> norm_num [halfSpan]
  have hne : hsp W k i ≠ 0 := by rcases ha with h | h <;> rw [h] <;> norm_num
  rcases hcase with h | ⟨h, hκ⟩ | h
  · refine ⟨k, i, 0, ?_⟩
    rw [S.edge_mass p k i j (-hsp W k i) 0 (by rw [hj', h]) (by
      rw [hv, h, height, if_neg (neg_ne_zero.2 hne)]) ?_]
    · simp [mass]
    · intro z
      have h1 := dom_left A L
      exact h1 z
  · refine ⟨k, i, 1, ?_⟩
    rw [S.edge_mass p k i j 0 (X k i 2 / β) (by rw [hj', h]) (by
      rw [hv, h, height, if_pos rfl]) ?_]
    · simp [mass, hκ]
    · intro z
      have h1 := dom_central A L z
      rw [hκ] at h1
      simpa [cut] using h1
  · refine ⟨k, i, 2, ?_⟩
    rw [S.edge_mass p k i j (hsp W k i) 0 (by rw [hj', h]) (by
      rw [hv, h, height, if_neg hne]) ?_]
    · simp [mass]
    · exact fun z => dom_right A L z

end Scale
end PlanarPacking
