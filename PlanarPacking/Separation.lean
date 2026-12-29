module
public import PlanarPacking.Shape

/-!
# Polygons of incongruent words are far apart, even after a rotation or a reflection
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

theorem centreOff_injective (b : Bool) : Function.Injective (centreOff b) := by
  revert b; decide

theorem card_centres {m : ℕ} (w : Fin m → Bool) : (centres w).card = 3 * m := by
  rw [centres, Finset.card_image_of_injective, Finset.card_univ]
  · simp [mul_comm]
  · rintro ⟨k, i⟩ ⟨k', i'⟩ h
    have h1 := centre_lt w (k, i)
    have h2 := centre_lt w (k', i')
    simp only at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    simp only [centre] at h
    have h3 := centreOff_lt (w k) i
    have h4 := centreOff_lt (w k') i'
    have h5 : k = k' := by ext; omega
    subst h5
    rw [centreOff_injective (w k) (show centreOff (w k) i = centreOff (w k) i' by omega)]

/-- Twice the centre of a group, as an integer. -/
def ctr2 (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : ℤ := 16 * k + centreOff (W k) i

theorem ctr2_cast (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : (ctr2 W k i : ℝ) = 2 * ctr W k i := by
  simp only [ctr2, ctr]; push_cast; ring

theorem ctr2_natCast {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) (k : Fin m) (i : Fin 3) :
    ctr2 (extW hm w) (k : ℕ) i = centre w (k, i) := by
  simp [ctr2, extW, idx_natCast, centre]

theorem ctr2_mem {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) (k : ℤ) (i : Fin 3) :
    ((ctr2 (extW hm w) k i : ℤ) : ZMod (16 * m)) ∈ centres w := by
  refine Finset.mem_image.2 ⟨(idx hm k, i), Finset.mem_univ _, ?_⟩
  have h0 : 0 ≤ k % m := Int.emod_nonneg _ (by omega)
  have h1 : ((idx hm k : ℕ) : ℤ) = k % m := by simp [idx, h0]
  have h2 : ((centre w (idx hm k, i) : ℕ) : ℤ) = ctr2 (extW hm w) k i - (16 * m : ℕ) * (k / m) := by
    simp only [centre, ctr2, extW]
    push_cast
    rw [h1, Int.emod_def]; ring
  have h3 : (((centre w (idx hm k, i) : ℕ) : ℤ) : ZMod (16 * m)) =
      ((ctr2 (extW hm w) k i : ℤ) : ZMod (16 * m)) := by
    rw [h2, Int.cast_sub, Int.cast_mul, Int.cast_natCast (16 * m), ZMod.natCast_self]; ring
  rw [← h3, Int.cast_natCast]

/-- If an affine map of slope `±1` almost carries every centre of `w` to a centre of `v`, then
the words are congruent. -/
theorem congruent_of_near {m : ℕ} (hm : 0 < m) {v w : Fin m → Bool} (e : ℤˣ) (t : ℝ)
    (h : ∀ k i, ∃ (k' : ℤ) (i' : Fin 3) (n : ℤ),
      |(e : ℤ) * ctr (extW hm w) k i + t + 16 * m * n - ctr (extW hm v) k' i'| ≤ 1 / 20) :
    Congruent w v := by
  refine ⟨e, ((round (2 * t) : ℤ) : ZMod (16 * m)), Eq.symm ?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨k, i⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k', i', n, hn⟩ := h (k : ℕ) i
    have h1 : |2 * t - ((ctr2 (extW hm v) k' i' - e * ctr2 (extW hm w) (k : ℕ) i - 32 * m * n : ℤ) : ℝ)|
        ≤ 1 / 10 := by
      push_cast
      rw [ctr2_cast, ctr2_cast]
      have : ∀ a b c d : ℝ, |a + b + c - d| ≤ 1 / 20 → |2 * b - (2 * d - 2 * a - 2 * c)| ≤ 1 / 10 := by
        intro a b c d h
        rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]
      have := this _ _ _ _ hn
      convert this using 2
      push_cast; ring
    have h2 := (round_le (2 * t) (ctr2 (extW hm v) k' i' - e * ctr2 (extW hm w) (k : ℕ) i - 32 * m * n)).trans h1
    have h3 : round (2 * t) = ctr2 (extW hm v) k' i' - e * ctr2 (extW hm w) (k : ℕ) i - 32 * m * n := by
      have h4 : |((round (2 * t) -
          (ctr2 (extW hm v) k' i' - e * ctr2 (extW hm w) (k : ℕ) i - 32 * m * n) : ℤ) : ℝ)| < 1 := by
        rw [Int.cast_sub]
        rw [abs_le] at h1 h2
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h5 : |round (2 * t) -
          (ctr2 (extW hm v) k' i' - e * ctr2 (extW hm w) (k : ℕ) i - 32 * m * n)| < 1 := by
        exact_mod_cast h4
      have := Int.abs_lt_one_iff.1 h5
      omega
    have h6 := ctr2_mem hm v k' i'
    convert h6 using 1
    have h7 : ((16 * m : ℕ) : ZMod (16 * m)) = 0 := ZMod.natCast_self _
    push_cast at h7
    rw [h3, ctr2_natCast]
    push_cast
    rw [Units.smul_def, zsmul_eq_mul]
    linear_combination (-2 * (n : ZMod (16 * m))) * h7
  · rw [card_centres, Finset.card_image_of_injective, card_centres]
    intro x y hxy
    simpa using hxy

/-- **Separation.** Polygons of incongruent words, with outer radius normalised, stay at distance
at least `1 / β` from each other after any rotation or reflection. -/
theorem separated {β Δ : ℝ} {m : ℕ} (hm : 0 < m) {v w : Fin m → Bool}
    {X Y : ℤ → Fin 3 → Fin 3 → ℝ} (S : Scale 5 β Δ m (extW hm v) X)
    (T : Scale 5 β Δ m (extW hm w) Y) (hM : 10 ^ 6 ≤ β * Δ ^ 2) {R R' : ℝ}
    (hR : |R - 1| ≤ 8 / β) (hR' : |R' - 1| ≤ 8 / β) (hvw : ¬ Congruent w v)
    (U : Plane ≃ₗᵢ[ℝ] Plane)
    (hne : Metric.hausdorffEDist (R⁻¹ • bodyPl β Δ m (extW hm v) X)
      (U '' (R'⁻¹ • bodyPl β Δ m (extW hm w) Y)) ≠ ⊤) :
    1 / β ≤ Metric.hausdorffDist (R⁻¹ • bodyPl β Δ m (extW hm v) X)
      (U '' (R'⁻¹ • bodyPl β Δ m (extW hm w) Y)) := by
  by_contra hcon
  push Not at hcon
  apply hvw
  obtain ⟨e, φ, hU⟩ := isometry_dir U
  have hβ := (S.adm 0 0).pos
  have hΔ := S.Δpos
  have hΔ1 := S.hΔ1
  have hβ1 : 10 ^ 6 ≤ β := by
    have : Δ ^ 2 ≤ 1 := by
      calc Δ ^ 2 ≤ (1 / 100) ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
    calc (10 : ℝ) ^ 6 ≤ β * Δ ^ 2 := hM
      _ ≤ β * 1 := by gcongr
      _ = β := mul_one _
  set z := 1 / β with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 / 10 ^ 6 := one_div_le_one_div_of_le (by norm_num) hβ1
  have hdiv : ∀ c : ℝ, c / β = c * z := fun c => by rw [hz]; ring
  rw [hdiv, abs_le] at hR hR'
  have hRpos : 0 < R := by linarith [hR.1]
  have hRpos' : 0 < R' := by linarith [hR'.1]
  refine congruent_of_near hm e (φ / Δ) fun k i => ?_
  -- the image of the apex of the group `(k, i)`
  have hA := T.apex_mem k i
  set a := 1 + (Y k i 0 - 3) / β with ha
  set α := (ctr (extW hm w) k i + Y k i 1) * Δ with hα
  have hYb := abs_le.1 (T.hb k i)
  have ha1 : 1 - 8 * z ≤ a := by
    rw [ha, hdiv]
    have := mul_le_mul_of_nonneg_right (show (-8 : ℝ) ≤ Y k i 0 - 3 by linarith [hYb.1]) hz0.le
    linarith
  have hUA : (R'⁻¹ * a) • dir ((e : ℤ) * α + φ) ∈ U '' (R'⁻¹ • bodyPl β Δ m (extW hm w) Y) := by
    refine ⟨R'⁻¹ • (a • dir α), smul_mem_smul_set hA, ?_⟩
    rw [map_smul, map_smul, hU, smul_smul]
  obtain ⟨y', hy', hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hUA hcon hne
  obtain ⟨y, hy, rfl⟩ := hy'
  obtain ⟨y0, rfl⟩ := exists_toPl y
  obtain ⟨ρ, θ, hρ, rfl⟩ := exists_polar y0
  rw [toPl_polar] at hy hd
  simp only at hd
  rw [smul_smul, dist_eq_norm] at hd
  have hb1 : 1 - 16 * z ≤ R'⁻¹ * a := by
    rw [inv_mul_eq_div, le_div_iff₀ hRpos']
    have h1 : (1 - 16 * z) * R' ≤ (1 - 16 * z) * (1 + 8 * z) :=
      mul_le_mul_of_nonneg_left (by linarith [hR'.2]) (by linarith)
    have h2 : (1 - 16 * z) * (1 + 8 * z) = 1 - 8 * z - 128 * z ^ 2 := by ring
    linarith [sq_nonneg z]
  have hb2 : 1 - 17 * z ≤ R⁻¹ * ρ := by
    have h1 := norm_sub_norm_le ((R'⁻¹ * a) • dir ((e : ℤ) * α + φ)) ((R⁻¹ * ρ) • dir θ)
    rw [norm_smul_dir (by linarith), norm_smul_dir (by positivity), norm_sub_rev] at h1
    linarith
  obtain ⟨n, hn⟩ := angle_close (by linarith) (by linarith) hz0.le hd.le
  have hρ1 : 1 - 25 / β ≤ ρ := by
    rw [hdiv]
    have h1 : (1 - 17 * z) * R ≤ ρ := by
      have := mul_le_mul_of_nonneg_right hb2 hRpos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hRpos.ne'] at this
    have h2 : (1 - 17 * z) * (1 - 8 * z) ≤ (1 - 17 * z) * R :=
      mul_le_mul_of_nonneg_left (by linarith [hR.1]) (by linarith)
    have h3 : (1 - 17 * z) * (1 - 8 * z) = 1 - 25 * z + 136 * z ^ 2 := by ring
    linarith [sq_nonneg z]
  obtain ⟨k', i', hc⟩ := S.near_centre hρ hy hρ1
  refine ⟨k', i', n, ?_⟩
  have hc' : |θ / Δ - ctr (extW hm v) k' i' - X k' i' 1| ≤ 1 / 500 := by
    refine hc.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have hn' : |θ / Δ - ((e : ℤ) * (ctr (extW hm w) k i + Y k i 1) + φ / Δ) - 16 * m * n| ≤ 1 / 500 := by
    have h1 : θ / Δ - ((e : ℤ) * (ctr (extW hm w) k i + Y k i 1) + φ / Δ) - 16 * m * n =
        (θ - ((e : ℤ) * α + φ) - n * (2 * π)) / Δ := by
      rw [hα, ← S.hΔ]; field_simp; ring
    rw [h1, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    refine hn.trans ?_
    have h2 : z * (β * Δ ^ 2) = Δ ^ 2 := by rw [hz]; field_simp
    have h3 : z * 10 ^ 6 ≤ Δ ^ 2 := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left hM hz0.le
    have h4 : Δ ^ 2 ≤ 1 / 100 * Δ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right hΔ1 hΔ.le
    linarith
  have hs := abs_le.1 (S.hs k' i')
  have hs' := abs_le.1 (T.hs k i)
  have he : |((e : ℤ) : ℝ) * Y k i 1| ≤ 1 / 200 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simpa using T.hs k i
  rw [abs_le] at hc' hn' he ⊢
  rw [mul_add] at hn'
  constructor <;> linarith [hc'.1, hc'.2, hn'.1, hn'.2, he.1, he.2, hs.1, hs.2]

end PlanarPacking
