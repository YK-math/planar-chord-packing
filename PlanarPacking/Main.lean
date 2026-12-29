module
public import PlanarPacking.Separation

/-!
# Exponentially many separated solutions with one chord measure
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

theorem convex_poly {ι : Type*} (u : ι → Plane) (h : ι → ℝ) : Convex ℝ (poly u h) := by
  have : poly u h = ⋂ i, {y | ⟪y, u i⟫ ≤ h i} := by ext; simp [poly]
  rw [this]
  refine convex_iInter fun i => ?_
  have := convex_halfSpace_le (𝕜 := ℝ) (f := fun y : Plane => ⟪y, u i⟫)
    ⟨fun x y => inner_add_left _ _ _, fun c x => by simp [inner_smul_left]⟩ (h i)
  exact this

theorem norm_le_outerRadius {K : Set Plane} {R : ℝ} (h : ∀ y ∈ K, ‖y‖ ≤ R) {y : Plane}
    (hy : y ∈ K) : ‖y‖ ≤ outerRadius K :=
  le_csSup ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact h z hz⟩ ⟨y, hy, rfl⟩

theorem outerRadius_le {K : Set Plane} (hK : K.Nonempty) {R : ℝ} (h : ∀ y ∈ K, ‖y‖ ≤ R) :
    outerRadius K ≤ R :=
  csSup_le (hK.image _) (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem le_innerRadius {K : Set Plane} {R r : ℝ} (h : ∀ y ∈ K, ‖y‖ ≤ R)
    (hr : Metric.closedBall 0 r ⊆ K) : r ≤ innerRadius K := by
  refine le_csSup ⟨max R 0, fun s hs => ?_⟩ hr
  rcases le_total s 0 with h0 | h0
  · exact h0.trans (le_max_right _ _)
  · have h1 : s • dir 0 ∈ K := hs (by rw [mem_closedBall_zero_iff, norm_smul_dir h0])
    have h2 := h _ h1
    rw [norm_smul_dir h0] at h2
    exact h2.trans (le_max_left _ _)

/-- Two sets between the discs of radius `1 - δ` and `1`. -/
theorem hausdorffDist_le_of_between {A B : Set Plane} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ y ∈ A, ‖y‖ ≤ 1) (hB : ∀ y ∈ B, ‖y‖ ≤ 1)
    (hA' : Metric.closedBall 0 (1 - δ) ⊆ A) (hB' : Metric.closedBall 0 (1 - δ) ⊆ B)
    (hδ1 : δ ≤ 1) : Metric.hausdorffDist A B ≤ δ := by
  have key : ∀ x : Plane, ‖x‖ ≤ 1 →
      (1 - δ) • x ∈ Metric.closedBall (0 : Plane) (1 - δ) ∧ dist x ((1 - δ) • x) ≤ δ := by
    intro x hx
    constructor
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hx
    · have : x - (1 - δ) • x = δ • x := by rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg hδ]
      exact mul_le_of_le_one_right hδ hx
  exact Metric.hausdorffDist_le_of_mem_dist hδ
    (fun x hx => ⟨_, hB' (key x (hA x hx)).1, (key x (hA x hx)).2⟩)
    (fun x hx => ⟨_, hA' (key x (hB x hx)).1, (key x (hB x hx)).2⟩)

/-- A set whose radii are almost equal becomes close to the unit disc after rescaling. -/
theorem rescaled {K : Set Plane} {R r δ : ℝ} (h : ∀ y ∈ K, ‖y‖ ≤ R)
    (hr : Metric.closedBall 0 r ⊆ K) (hpos : 0 < outerRadius K)
    (hδ : 1 - δ ≤ r / outerRadius K) :
    (∀ y ∈ (outerRadius K)⁻¹ • K, ‖y‖ ≤ 1) ∧
      Metric.closedBall 0 (1 - δ) ⊆ (outerRadius K)⁻¹ • K := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    simp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_eq_div, div_le_one hpos]
    exact norm_le_outerRadius h hy
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    refine (mem_inv_smul_set_iff₀ hpos.ne' _ _).2 (hr ?_)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm,
      ← le_div_iff₀ hpos]
    exact hy.trans hδ

theorem shapeDist_le {K L : Set Plane} {R r δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hK : ∀ y ∈ K, ‖y‖ ≤ R) (hL : ∀ y ∈ L, ‖y‖ ≤ R)
    (hrK : Metric.closedBall 0 r ⊆ K) (hrL : Metric.closedBall 0 r ⊆ L)
    (hpK : 0 < outerRadius K) (hpL : 0 < outerRadius L)
    (hδK : 1 - δ ≤ r / outerRadius K) (hδL : 1 - δ ≤ r / outerRadius L) :
    shapeDist K L ≤ δ := by
  refine (ciInf_le ⟨0, ?_⟩ (LinearIsometryEquiv.refl ℝ Plane)).trans ?_
  · rintro _ ⟨U, rfl⟩; exact Metric.hausdorffDist_nonneg
  · obtain ⟨a1, a2⟩ := rescaled hK hrK hpK hδK
    obtain ⟨b1, b2⟩ := rescaled hL hrL hpL hδL
    simp only [LinearIsometryEquiv.coe_refl, image_id]
    exact hausdorffDist_le_of_between hδ0 a1 b1 a2 b2 hδ1

namespace Scale
variable {β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale 5 β Δ m W X)
include S

theorem isCompact_bodyPl : IsCompact (bodyPl β Δ m W X) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_poly ?_
  exact (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1 + 5 / β)).subset fun y hy => by
    rw [mem_closedBall_zero_iff]; exact S.norm_le hy

theorem inner_pos : 0 < 1 - 511 / 1000 * Δ ^ 2 - (5 + 2) / β := by
  have h1 : Δ ^ 2 ≤ (1 / 100) ^ 2 := by have := S.Δpos; have := S.hΔ1; gcongr
  have h2 := S.invβ
  have h3 : (5 + 2) / β = 7 * (1 / β) := by ring
  have h4 : 1 / β ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by
    linarith [(S.adm 0 0).hβ])
  rw [h3]; linarith

theorem zero_mem : (0 : Plane) ∈ bodyPl β Δ m W X :=
  S.ball_subset (by rw [mem_closedBall_zero_iff, norm_zero]; exact S.inner_pos.le)

/-- The polygon as a convex body. -/
noncomputable def cb : ConvexBody Plane where
  carrier := bodyPl β Δ m W X
  convex' := convex_poly _ _
  isCompact' := S.isCompact_bodyPl
  nonempty' := ⟨0, S.zero_mem⟩

theorem coe_cb : (S.cb : Set Plane) = bodyPl β Δ m W X := rfl

theorem outer_bd : |outerRadius (bodyPl β Δ m W X) - 1| ≤ 8 / β := by
  have hβ := (S.adm 0 0).pos
  have h1 := outerRadius_le ⟨0, S.zero_mem⟩ fun y hy => S.norm_le hy
  have h2 := S.apex_mem 0 0
  have h3 := (abs_le.1 (S.hb 0 0)).1
  have h4 : 1 - 8 / β ≤ 1 + (X 0 0 0 - 3) / β := by
    have : -8 / β ≤ (X 0 0 0 - 3) / β := by gcongr; linarith
    rw [neg_div] at this; linarith
  have h5 : 5 / β ≤ 8 / β := by gcongr; norm_num
  have h6 := norm_le_outerRadius (fun y hy => S.norm_le hy) h2
  have h7 : 0 ≤ 1 + (X 0 0 0 - 3) / β := by
    have h8 : 8 / β ≤ 8 / 1000 := by gcongr; linarith [(S.adm 0 0).hβ]
    linarith
  rw [norm_smul_dir h7] at h6
  rw [abs_le]; constructor <;> linarith

end Scale

/-- The choice of the number of blocks. -/
theorem exists_blocks {M : ℝ} (hM : 1 ≤ M) {β : ℝ} (hβ : (16 * √M) ^ 2 ≤ β) :
    ∃ m : ℕ, 0 < m ∧ M ≤ β * (π / (8 * m)) ^ 2 ∧ β * (π / (8 * m)) ^ 2 ≤ 4 * M ∧
      √β / (16 * √M) ≤ m ∧ (m : ℝ) ≤ √β := by
  have hs : 1 ≤ √M := by rw [← sqrt_one]; exact sqrt_le_sqrt hM
  have hs0 : 0 < √M := by linarith
  have hsM : √M ^ 2 = M := sq_sqrt (by linarith)
  have hb0 : 0 ≤ β := le_trans (by positivity) hβ
  have hsβ : √β ^ 2 = β := sq_sqrt hb0
  have hb1 : 16 * √M ≤ √β := le_sqrt_of_sq_le hβ
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  have hpi4 := pi_le_four
  set x := π * √β / (8 * √M) with hx
  have hx1 : √β / (8 * √M) ≤ x := by
    rw [hx]; gcongr; exact le_mul_of_one_le_left (sqrt_nonneg _) (by linarith)
  have hx2 : 2 ≤ √β / (8 * √M) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hf1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hf2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hm : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hxe : x * (8 * √M) = π * √β := by rw [hx]; field_simp
  have e : β * (π / (8 * (⌊x⌋₊ : ℝ))) ^ 2 = (π * √β / (8 * ⌊x⌋₊)) ^ 2 := by
    rw [← hsβ]; simp only [sqrt_sq (sqrt_nonneg β)]; ring
  refine ⟨⌊x⌋₊, by exact_mod_cast hm, ?_, ?_, ?_, ?_⟩
  · rw [e, ← hsM]
    refine pow_le_pow_left₀ hs0.le ?_ 2
    rw [le_div_iff₀ (by positivity), ← hxe]
    have := mul_le_mul_of_nonneg_right hf1 hs0.le
    linarith
  · have e2 : 4 * M = (2 * √M) ^ 2 := by rw [mul_pow, hsM]; norm_num
    rw [e, e2]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ (by positivity), ← hxe]
    have := mul_le_mul_of_nonneg_right (show x ≤ 2 * ⌊x⌋₊ by linarith) hs0.le
    linarith
  · have : √β / (16 * √M) = √β / (8 * √M) / 2 := by rw [div_div]; congr 1; ring
    rw [this]; linarith
  · refine hf1.trans ?_
    rw [hx, div_le_iff₀ (by positivity)]
    have h1 : π * √β ≤ 4 * √β := by gcongr
    have h2 : √β * 1 ≤ √β * √M := mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)
    linarith [sqrt_nonneg β]

theorem exp_count {m : ℕ} (hm : 400 ≤ m) {L : ℕ} (h : 2 ^ m ≤ L * (32 * m)) :
    exp (m / 4) ≤ L := by
  have hm' : (400 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 : ℝ) ^ m ≤ L * (32 * m) := by exact_mod_cast h
  have h2 : (2 : ℝ) ^ m = exp (m * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num)]
  have h3 : exp (m / 4) * exp (0.44 * m) ≤ exp (m * log 2) := by
    rw [← exp_add]
    apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_left log_two_gt_d9.le (by linarith : (0 : ℝ) ≤ m)
    linarith
  have h4 : 32 * m ≤ exp (0.44 * m) := by
    have := quadratic_le_exp_of_nonneg (show 0 ≤ 0.44 * (m : ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right hm' (by linarith : (0 : ℝ) ≤ m)
    have e : (0.44 * (m : ℝ)) ^ 2 / 2 = 0.0968 * (m * m) := by ring
    rw [e] at this
    linarith
  have h5 : exp (m / 4) * (32 * m) ≤ L * (32 * m) :=
    calc _ ≤ exp (m / 4) * exp (0.44 * m) := by gcongr
      _ ≤ _ := h3.trans (h2 ▸ h1)
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- **Theorem.** For every real `p` there are positive constants such that for every large real
`q` some equal-mass measure on equally spaced directions is the chord measure of at least
`exp (c₁ √q)` origin-symmetric convex bodies, whose shapes are pairwise at distance comparable
to `1 / q`, even after rotations and reflections. -/
theorem exists_separated_family (p : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ C > 0, ∃ q₀ > (3 : ℝ), ∀ q ≥ q₀,
      ∃ (N : ℕ) (M : ℝ) (L : ℕ) (K : Fin L → ConvexBody Plane),
        0 < N ∧ N ≤ C * √q ∧ 0 < M ∧ exp (c₁ * √q) ≤ L ∧
        (∀ i, (∀ x ∈ K i, -x ∈ K i) ∧ (interior (K i : Set Plane)).Nonempty ∧
          chordMeasure p q (K i) =
            ∑ j : Fin (2 * N), ENNReal.ofReal M • dirac (dir (((j : ℕ) : ℝ) * π / N)) ∧
          1 - C / q ≤ innerRadius (K i : Set Plane) / outerRadius (K i : Set Plane)) ∧
        ∀ i j, i ≠ j → c₂ / q ≤ shapeDist (K i) (K j) ∧ shapeDist (K i) (K j) ≤ C / q := by
  obtain ⟨N₀, hN₀⟩ := exists_equal_masses p (ρ := 1 / 200) (by norm_num) le_rfl
  set M₀ : ℝ := max N₀ (10 ^ 6) with hM₀
  have hMN : (N₀ : ℝ) ≤ M₀ := le_max_left _ _
  have hM6 : (10 : ℝ) ^ 6 ≤ M₀ := le_max_right _ _
  have hM1 : 1 ≤ M₀ := by linarith
  have hM0 : 0 < M₀ := by linarith
  have hsM : 0 < √M₀ := sqrt_pos.2 hM0
  set C : ℝ := 4 * (4 * M₀ + 12) with hC
  have hCpos : 0 < C := by positivity
  set β₀ : ℝ := (16 * √M₀ * 400) ^ 2 + 4 * M₀ * (N₀ + 1) ^ 2 + C with hβ₀
  refine ⟨1 / (128 * √M₀), by positivity, 1, one_pos, C, hCpos, β₀ + 3, ?_, fun q hq => ?_⟩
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
  have key := fun w => hN₀ β Δ m hm hΔ (hMN.trans m1) hΔsmall w
  choose X hS hmass _ using key
  obtain ⟨F, hF, hcard⟩ := exists_incongruent_words hm
  have hq : √(β + 3) ≤ 2 * √β := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hβpos.le]; linarith
  have hqβ : ∀ {a : ℝ}, 0 ≤ a → a / β ≤ 4 * a / (β + 3) := by
    intro a ha
    rw [div_le_div_iff₀ hβpos (by linarith)]
    have := mul_le_mul_of_nonneg_left (show β + 3 ≤ 4 * β by linarith) ha
    linarith
  have hCq1 : C / (β + 3) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hCq0 : 0 ≤ C / (β + 3) := by positivity
  -- the radii
  set r := 1 - 511 / 1000 * Δ ^ 2 - (5 + 2) / β with hr
  have hrat : ∀ w, 1 - C / (β + 3) ≤ r / outerRadius (bodyPl β Δ m (extW hm w) (X w)) := by
    intro w
    have h1 := (hS w).outer_bd
    have h2 := outerRadius_le ⟨0, (hS w).zero_mem⟩ fun y hy => (hS w).norm_le hy
    have h3 : 8 / β < 1 := by rw [div_lt_one hβpos]; linarith
    have h4 : 0 < outerRadius (bodyPl β Δ m (extW hm w) (X w)) := by linarith [(abs_le.1 h1).1]
    rw [le_div_iff₀ h4]
    have h5 : (4 * M₀ + 12) / β ≤ C / (β + 3) := hqβ (by positivity)
    have h6 : Δ ^ 2 ≤ 4 * M₀ / β := by rw [le_div_iff₀ hβpos]; linarith
    have h7 : (4 * M₀ + 12) / β = 4 * M₀ / β + (5 + 2) / β + 5 / β := by ring
    calc (1 - C / (β + 3)) * outerRadius (bodyPl β Δ m (extW hm w) (X w))
        ≤ (1 - C / (β + 3)) * (1 + 5 / β) := by gcongr
      _ = 1 + 5 / β - C / (β + 3) - C / (β + 3) * (5 / β) := by ring
      _ ≤ 1 + 5 / β - C / (β + 3) := by
          have : 0 ≤ C / (β + 3) * (5 / β) := by positivity
          linarith
      _ ≤ r := by rw [hr]; linarith [sq_nonneg Δ]
  have hRpos : ∀ w, 0 < outerRadius (bodyPl β Δ m (extW hm w) (X w)) := by
    intro w
    have h1 := (hS w).outer_bd
    have h3 : 8 / β < 1 := by rw [div_lt_one hβpos]; linarith
    linarith [(abs_le.1 h1).1]
  refine ⟨8 * m, massUnit β Δ, F.card, fun i => (hS (F.equivFin.symm i)).cb, by omega, ?_, ?_, ?_,
    fun i => ⟨fun x hx => (hS _).neg_mem hx, ?_, ?_, ?_⟩, fun i j hij => ⟨?_, ?_⟩⟩
  · push_cast
    have h1 : √β ≤ √(β + 3) := sqrt_le_sqrt (by linarith)
    calc 8 * (m : ℝ) ≤ 8 * √(β + 3) := by linarith
      _ ≤ C * √(β + 3) := by gcongr; linarith
  · rw [massUnit]; positivity
  · refine le_trans (exp_le_exp.2 ?_) (exp_count hm400 hcard)
    calc 1 / (128 * √M₀) * √(β + 3) ≤ 1 / (128 * √M₀) * (2 * √β) := by gcongr
      _ = √β / (16 * √M₀) / 4 := by field_simp; norm_num
      _ ≤ m / 4 := by gcongr
  · refine ⟨0, mem_interior.2 ⟨Metric.ball 0 r, ?_, Metric.isOpen_ball, ?_⟩⟩
    · exact Metric.ball_subset_closedBall.trans (hS _).ball_subset
    · exact Metric.mem_ball_self (hS (F.equivFin.symm i)).inner_pos
  · rw [Scale.coe_cb, (hS _).chordMeasure_eq p (hmass _)]
    refine Fintype.sum_equiv (finCongr (by ring)) _ _ fun j => ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 3
    rw [← hΔ]; push_cast; field_simp
  · rw [Scale.coe_cb]
    refine (hrat (F.equivFin.symm i)).trans ?_
    have := le_innerRadius (fun y hy => (hS (F.equivFin.symm i)).norm_le hy) (hS _).ball_subset
    exact div_le_div_of_nonneg_right this (hRpos _).le
  · rw [Scale.coe_cb, Scale.coe_cb]
    have hne : ((F.equivFin.symm j : _) : Fin m → Bool) ≠ (F.equivFin.symm i : _) := by
      intro h; exact hij (F.equivFin.symm.injective (Subtype.ext h)).symm
    have h1 : 1 / (β + 3) ≤ 1 / β := one_div_le_one_div_of_le hβpos (by linarith)
    refine h1.trans (le_ciInf fun U => ?_)
    refine separated hm (hS _) (hS _) (hM6.trans m1) (hS _).outer_bd (hS _).outer_bd
      (hF _ (F.equivFin.symm j).2 _ (F.equivFin.symm i).2 hne) U ?_
    have c1 := (hS (F.equivFin.symm i)).isCompact_bodyPl
    have c2 := (hS (F.equivFin.symm j)).isCompact_bodyPl
    refine Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ?_ ?_ ?_ ?_
    · exact ⟨_, smul_mem_smul_set (hS (F.equivFin.symm i)).zero_mem⟩
    · exact ⟨_, mem_image_of_mem _ (smul_mem_smul_set (hS (F.equivFin.symm j)).zero_mem)⟩
    · exact (c1.smul _).isBounded
    · exact ((c2.smul _).image U.continuous).isBounded
  · rw [Scale.coe_cb, Scale.coe_cb]
    exact shapeDist_le hCq0 hCq1 (fun y hy => (hS _).norm_le hy) (fun y hy => (hS _).norm_le hy)
      (hS _).ball_subset (hS _).ball_subset (hRpos _) (hRpos _) (hrat _) (hrat _)

end PlanarPacking
