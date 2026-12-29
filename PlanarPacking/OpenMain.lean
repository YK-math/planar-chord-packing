module
public import PlanarPacking.Open

/-!
# The theorem for an open set of measures
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

/-- **Theorem.** For every real `p` there are positive constants such that for every large real
`q` there are an equal-mass measure on equally spaced directions and an open set `𝒰` of finite
measures around it (in the weak topology), such that every measure in `𝒰` which is even and
carried by the unit circle is the chord measure of at least `exp (c₁ √q)` origin-symmetric convex
bodies, whose shapes are pairwise at distance comparable to `1 / q`, even after rotations and
reflections. -/
theorem exists_open_separated (p : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ C > 0, ∃ q₀ > (3 : ℝ), ∀ q ≥ q₀,
      ∃ (N : ℕ) (M : ℝ) (L : ℕ) (𝒰 : Set (FiniteMeasure Plane)),
        0 < N ∧ N ≤ C * √q ∧ 0 < M ∧ exp (c₁ * √q) ≤ L ∧ IsOpen 𝒰 ∧
        (⟨equalMass N M, inferInstance⟩ : FiniteMeasure Plane) ∈ 𝒰 ∧
        ∀ μ ∈ 𝒰, IsEvenOnCircle (μ : Measure Plane) →
          ∃ K : Fin L → ConvexBody Plane, SeparatedSolutions p q c₂ C (μ : Measure Plane) K := by
  obtain ⟨N₀, hN₀⟩ := exists_family p
  set M₀ : ℝ := max N₀ (10 ^ 6) with hM₀
  have hMN : (N₀ : ℝ) ≤ M₀ := le_max_left _ _
  have hM6 : (10 : ℝ) ^ 6 ≤ M₀ := le_max_right _ _
  have hM1 : 1 ≤ M₀ := by linarith
  have hM0 : 0 < M₀ := by linarith
  have hsM : 0 < √M₀ := sqrt_pos.2 hM0
  set C : ℝ := 4 * (4 * M₀ + 13) with hC
  have hCpos : 0 < C := by positivity
  set β₀ : ℝ := (16 * √M₀ * 400) ^ 2 + 4 * M₀ * (N₀ + 1) ^ 2 + C with hβ₀
  refine ⟨1 / (128 * √M₀), by positivity, 1 / 2, by norm_num, C, hCpos, β₀ + 3, ?_, fun q hq => ?_⟩
  · have : 0 < β₀ := by positivity
    linarith
  obtain ⟨β, rfl⟩ : ∃ β, q = β + 3 := ⟨q - 3, by ring⟩
  have hβ : β₀ ≤ β := by linarith
  have t1 : 0 ≤ (16 * √M₀ * 400) ^ 2 := by positivity
  have t2 : 0 ≤ 4 * M₀ * ((N₀ : ℝ) + 1) ^ 2 := by positivity
  have b1 : (16 * √M₀ * 400) ^ 2 ≤ β := by linarith
  have b2 : 4 * M₀ * ((N₀ : ℝ) + 1) ^ 2 ≤ β := by linarith
  have b3 : C ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  obtain ⟨m, hm, m1, m2, m3, m4⟩ := exists_blocks hM1 (β := β) (le_trans (by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith) b1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Δ := π / (8 * m) with hΔdef
  have hΔpos : 0 < Δ := by have := pi_pos; positivity
  have hΔ : 8 * m * Δ = π := by rw [hΔdef]; field_simp
  have hΔsmall : Δ ≤ 1 / (N₀ + 1) := by
    rw [le_div_iff₀ (by positivity)]
    refine abs_le_of_sq_le_sq' (b := (1 : ℝ)) ?_ zero_le_one |>.2
    have h1 := mul_le_mul_of_nonneg_right m2 (sq_nonneg ((N₀ : ℝ) + 1))
    have h2 : β * (Δ * (N₀ + 1)) ^ 2 ≤ β * 1 := by
      calc _ = β * Δ ^ 2 * (N₀ + 1) ^ 2 := by ring
        _ ≤ _ := h1
        _ ≤ _ := by linarith
    rw [one_pow]
    exact le_of_mul_le_mul_left h2 hβpos
  have hm400 : 400 ≤ m := by
    have h1 : 16 * √M₀ * 400 ≤ √β := le_sqrt_of_sq_le b1
    have h2 : (400 : ℝ) ≤ √β / (16 * √M₀) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast h2.trans m3
  obtain ⟨ρ, hρ, ε₀, hε₀, hfam⟩ := hN₀ β Δ m hm hΔ (hMN.trans m1) hΔsmall hβpos
  choose lo hi F hS using hfam
  have hUpos : 0 < massUnit β Δ := by rw [massUnit]; positivity
  set η : ℝ := 1 / (4 * β) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := by
    rw [hη]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  choose ε hε hsol using fun w => (F w).persist hη0 (by linarith)
  obtain ⟨ε', hε', hle⟩ : ∃ ε' > 0, ∀ w, ε' ≤ ε w := by
    obtain ⟨w, hw⟩ := Finite.exists_min ε
    exact ⟨ε w, hε w, hw⟩
  obtain ⟨S, hF, hcard⟩ := exists_incongruent_words hm
  have hq : √(β + 3) ≤ 2 * √β := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hβpos.le]; linarith
  have hqβ : ∀ {a : ℝ}, 0 ≤ a → a / β ≤ 4 * a / (β + 3) := by
    intro a ha
    rw [div_le_div_iff₀ hβpos (by linarith)]
    have := mul_le_mul_of_nonneg_left (show β + 3 ≤ 4 * β by linarith) ha
    linarith
  have hCq1 : C / (β + 3) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hCq0 : 0 ≤ C / (β + 3) := by positivity
  refine ⟨8 * m, massUnit β Δ, S.card, nbhd (dirs m Δ) (massUnit β Δ) ρ ε', by omega, ?_, hUpos, ?_,
    isOpen_nbhd _ _ _ hρ, equalMass_mem hm hΔ hUpos.le hρ hε' (F fun _ => true).sep, ?_⟩
  · push_cast
    have h1 : √β ≤ √(β + 3) := sqrt_le_sqrt (by linarith)
    calc 8 * (m : ℝ) ≤ 8 * √(β + 3) := by linarith
      _ ≤ C * √(β + 3) := by gcongr; linarith
  · refine le_trans (exp_le_exp.2 ?_) (exp_count hm400 hcard)
    calc 1 / (128 * √M₀) * √(β + 3) ≤ 1 / (128 * √M₀) * (2 * √β) := by gcongr
      _ = √β / (16 * √M₀) / 4 := by field_simp; norm_num
      _ ≤ m / 4 := by gcongr
  intro μ hμ hμe
  have key := fun w => hsol w μ inferInstance hμe.carried hμe.even
    (fun u hu => (hμ.1 u hu).trans_le (hle w)) (hμ.2.trans_le (hle w))
  choose x hx K hK k1 k2 k3 k4 using key
  have hSc := fun w => hS w (x w) (hx w)
  have hP := fun w => (hSc w).between
  have hpoly : ∀ w, polyF (dirs m Δ)
      (supp (bodyPl β Δ m (extW hm w) (extX hm (x w)))) = bodyPl β Δ m (extW hm w) (extX hm (x w)) :=
    fun w => (hSc w).polyF_supp
  simp_rw [hpoly] at k2 k3
  -- the radii
  set r := (1 - η) * rIn β Δ with hr
  have hball : ∀ w, Metric.closedBall 0 r ⊆ K w := by
    intro w y hy
    rw [mem_closedBall_zero_iff] at hy
    have h0 : 0 < 1 - η := by linarith
    refine k2 w ((mem_smul_set_iff_inv_smul_mem₀ h0.ne' _ _).2 ((hP w).lower ?_))
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_le_iff₀ h0]
    exact hy
  have hrat : ∀ w, 1 - C / (β + 3) ≤ r / outerRadius (K w) := by
    intro w
    have h2 := outerRadius_le ⟨0, (hK w).zero_mem⟩ fun y hy => (hK w).norm_le hy
    rw [le_div_iff₀ (hK w).outerRadius_pos]
    have h5 : (4 * M₀ + 13) / β ≤ C / (β + 3) := hqβ (by positivity)
    have h6 : Δ ^ 2 ≤ 4 * M₀ / β := by rw [le_div_iff₀ hβpos]; linarith
    have h7 : (4 * M₀ + 13) / β = 4 * M₀ / β + (5 + 2) / β + 5 / β + 4 * η := by
      rw [hη]; field_simp; ring
    have h8 : rIn β Δ ≤ 1 := by
      rw [rIn]
      have : 0 ≤ (5 + 2) / β := by positivity
      linarith [sq_nonneg Δ]
    have h9 : η * rIn β Δ ≤ η * 1 := by gcongr
    calc (1 - C / (β + 3)) * outerRadius (K w) ≤ (1 - C / (β + 3)) * (1 + 5 / β) := by gcongr; exact h2
      _ = 1 + 5 / β - C / (β + 3) - C / (β + 3) * (5 / β) := by ring
      _ ≤ 1 + 5 / β - C / (β + 3) := by
          have : 0 ≤ C / (β + 3) * (5 / β) := by positivity
          linarith
      _ ≤ r := by rw [hr, sub_mul, one_mul]; rw [rIn] at h9 ⊢; linarith [sq_nonneg Δ]
  refine ⟨fun i => (hK (S.equivFin.symm i)).body, fun i => k1 _,
    fun i => (hK _).interior_nonempty, fun i => k4 _, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · rw [Between.coe_body]
    refine (hrat (S.equivFin.symm i)).trans ?_
    have := le_innerRadius (fun y hy => (hK (S.equivFin.symm i)).norm_le hy) (hball _)
    exact div_le_div_of_nonneg_right this (hK _).outerRadius_pos.le
  · rw [Between.coe_body, Between.coe_body]
    have hne : ((S.equivFin.symm j : _) : Fin m → Bool) ≠ (S.equivFin.symm i : _) := by
      intro h; exact hij (S.equivFin.symm.injective (Subtype.ext h)).symm
    have h1 : 1 / 2 / (β + 3) ≤ 1 / β - 2 * η := by
      have e : 1 / β - 2 * η = 1 / 2 / β := by rw [hη]; field_simp; norm_num
      rw [e]; exact div_le_div_of_nonneg_left (by norm_num) hβpos (by linarith)
    refine h1.trans (separated_perturb (hP _) (hK _) (hP _) (hK _) hη0.le (by linarith)
      (k2 _) (k3 _) (k2 _) (k3 _) fun U => ?_)
    refine separated hm (hSc _) (hSc _) (hM6.trans m1) (hSc _).outer_bd (hSc _).outer_bd
      (hF _ (S.equivFin.symm j).2 _ (S.equivFin.symm i).2 hne) U ?_
    have := (hP (S.equivFin.symm i)).edist_ne_top (hP (S.equivFin.symm j))
      (outerRadius (bodyPl β Δ m (extW hm (S.equivFin.symm i)) (extX hm (x (S.equivFin.symm i)))))⁻¹
      (outerRadius (bodyPl β Δ m (extW hm (S.equivFin.symm j)) (extX hm (x (S.equivFin.symm j)))))⁻¹
      (.refl ℝ _) U
    simpa only [LinearIsometryEquiv.coe_refl, image_id] using this
  · rw [Between.coe_body, Between.coe_body]
    exact shapeDist_le hCq0 hCq1 (fun y hy => (hK _).norm_le hy) (fun y hy => (hK _).norm_le hy)
      (hball _) (hball _) (hK _).outerRadius_pos (hK _).outerRadius_pos (hrat _) (hrat _)

end PlanarPacking
