module
public import PlanarPacking.Index

/-!
# The polygons of a word form a family with a corrected map
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

theorem extW_nat {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) (k : Fin m) :
    extW hm w ((k : ℕ) : ℤ) = w k := by simp only [extW, idx_natCast]

/-- Parameters close to the roots satisfy the conditions on the scales. -/
theorem scale_of_near {β Δ : ℝ} {m : ℕ} (hm : 0 < m) (hΔ : 8 * m * Δ = π)
    (hM : 25000 ≤ β * Δ ^ 2) (hΔ3 : Δ ≤ 1 / 100) (w : Fin m → Bool)
    {x : (Fin m × Fin 3) × Fin 3 → ℝ}
    (hx : ∀ g c, |x (g, c) - root (kind (w g.1) g.2) c| ≤ 1 / 200) :
    Scale 5 β Δ m (extW hm w) (extX hm x) := by
  have hn : ∀ k i c, |extX hm x k i c - root (kind (extW hm w k) i) c| ≤ 1 / 200 :=
    fun k i c => hx (idx hm k, i) c
  refine ⟨by norm_num, hm, hΔ, hΔ3, by linarith, fun k => ?_, fun k => ?_, fun k i => ?_,
    fun k i => ?_, fun k i => ?_, fun k i => ?_⟩
  · simp only [extW, idx_add]
  · funext i c; simp only [extX, idx_add]
  · have h1 := abs_le.1 (hn k i 0)
    have h2 := abs_le.1 (root_bounds (kind (extW hm w k) i)).1
    rw [abs_le]; constructor <;> linarith
  · have h1 := hn k i 1
    rwa [(root_bounds (kind (extW hm w k) i)).2.1, sub_zero] at h1
  · by_cases h : kind (extW hm w k) i = true
    · left
      have h1 := abs_le.1 (hn k i 2)
      rw [(root_bounds (kind (extW hm w k) i)).2.2.1 h] at h1
      linarith
    · right; simpa using h
  · have h1 := abs_le.1 (hn k i 2)
    have h2 := (root_bounds (kind (extW hm w k) i)).2.2.2
    linarith

/-- The radii of the discs around which the polygons lie. -/
noncomputable def rIn (β Δ : ℝ) : ℝ := 1 - 511 / 1000 * Δ ^ 2 - (5 + 2) / β

noncomputable def rOut (β : ℝ) : ℝ := 1 + 5 / β

theorem Scale.between {β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
    (S : Scale 5 β Δ m W X) : Between (rIn β Δ) (rOut β) (bodyPl β Δ m W X) :=
  ⟨S.inner_pos, convex_poly _ _, isClosed_poly, S.ball_subset, fun y hy => by
    rw [mem_closedBall_zero_iff]; exact S.norm_le hy⟩

/-- A polygon is determined by its support values at its normals. -/
theorem Scale.polyF_supp {β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
    (S : Scale 5 β Δ m W X) :
    polyF (dirs m Δ) (supp (bodyPl β Δ m W X)) = bodyPl β Δ m W X := by
  ext y
  constructor
  · intro h j
    exact (h _ (mem_dirs.2 ⟨j, j.2, rfl⟩)).trans (S.between.supp_le fun z hz => hz j)
  · intro h u _
    exact S.between.le_supp h u

theorem continuous_hval {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {β Δ : ℝ} {W : ℤ → Bool}
    {X : E → ℤ → Fin 3 → Fin 3 → ℝ} (hX : ∀ k i c, Continuous fun e => X e k i c) (j : ℤ) :
    Continuous fun e => hval β Δ W (X e) j :=
  continuous_height (fun c => hX _ _ c) _

/-- Convergence of the polygons. -/
theorem conv_bodyPl {β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℕ → ℤ → Fin 3 → Fin 3 → ℝ}
    {X₀ : ℤ → Fin 3 → Fin 3 → ℝ} (S : Scale 5 β Δ m W X₀)
    (h : ∀ j : ℤ, Tendsto (fun n => hval β Δ W (X n) j) atTop (𝓝 (hval β Δ W X₀ j))) :
    Conv (fun n => bodyPl β Δ m W (X n)) (bodyPl β Δ m W X₀) := by
  have hinj := dir_injOn S.hm S.hΔ
  let H : (ℤ → Fin 3 → Fin 3 → ℝ) → Plane → ℝ := fun Y =>
    Function.extend (fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ))
      (fun j => hval β Δ W Y (j : ℕ)) 0
  have hH : ∀ Y (j : Fin (16 * m)), H Y (dir (((j : ℕ) : ℝ) * Δ)) = hval β Δ W Y (j : ℕ) :=
    fun Y j => hinj.extend_apply _ _ j
  have e : ∀ Y, bodyPl β Δ m W Y = polyF (dirs m Δ) (H Y) := by
    intro Y
    ext y
    constructor
    · intro h u hu
      obtain ⟨j, hj, rfl⟩ := mem_dirs.1 hu
      exact (h ⟨j, hj⟩).trans (hH Y ⟨j, hj⟩).ge
    · intro h j
      exact (h _ (mem_dirs.2 ⟨j, j.2, rfl⟩)).trans (hH Y j).le
  simp_rw [e]
  refine conv_polyF (fun u hu => ?_) fun u hu => ?_
  · obtain ⟨j, hj, rfl⟩ := mem_dirs.1 hu
    rw [show H X₀ (dir (j * Δ)) = _ from hH X₀ ⟨j, hj⟩]; exact S.hval_pos _
  · obtain ⟨j, hj, rfl⟩ := mem_dirs.1 hu
    have := fun Y => hH Y ⟨j, hj⟩
    simp only at this
    simp_rw [this]
    exact h _

open scoped Classical in
/-- The normalised values attached to a group. -/
noncomputable def vals {m : ℕ} (β Δ : ℝ) (w : Fin m → Bool) (x : (Fin m × Fin 3) × Fin 3 → ℝ)
    (y : Plane → ℝ) (g : Fin m × Fin 3) (c : Fin 3) : ℝ :=
  if Valid (w g.1) g.2 c then y (nrmOf Δ w g c) / massUnit β Δ else x (g, 2) + 1

/-- The corrected map. -/
noncomputable def corr {m : ℕ} (β Δ : ℝ) (w : Fin m → Bool) (x : (Fin m × Fin 3) × Fin 3 → ℝ)
    (y : Plane → ℝ) (z : (Fin m × Fin 3) × Fin 3) : ℝ :=
  x z - invLin (kind (w z.1.1) z.1.2) (fun c => vals β Δ w x y z.1 c - 1) z.2

/-- The polygons of the words form families, with constants which do not depend on the word. -/
theorem exists_family (p : ℝ) :
    ∃ N : ℕ, ∀ (β Δ : ℝ) (m : ℕ) (hm : 0 < m), 8 * m * Δ = π → N ≤ β * Δ ^ 2 →
      Δ ≤ 1 / (N + 1) → 0 < β → ∃ ρ > 0, ∃ ε₀ > 0, ∀ w : Fin m → Bool, ∃ lo hi,
        Family p (β + 3) (rIn β Δ) (rOut β) (massUnit β Δ) ρ ε₀ lo hi (dirs m Δ)
          (fun x => supp (bodyPl β Δ m (extW hm w) (extX hm x))) (corr β Δ w) ∧
        ∀ x ∈ Icc lo hi, Scale 5 β Δ m (extW hm w) (extX hm x) := by
  choose r hr0 hrρ ε hε hbox using fun κ => exists_box κ (by norm_num : (0 : ℝ) < 1 / 200)
  set e := min (ε false) (ε true) / 2 with he
  have he0 : 0 < e := half_pos (lt_min (hε _) (hε _))
  have he1 : ∀ κ, e + e ≤ ε κ := by
    intro κ
    rw [he, add_halves]
    cases κ
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := uniform_mass p 5 he0
  refine ⟨max N₁ 25000, fun β Δ m hm hΔ hM hΔ1 hβ => ?_⟩
  have hM1 : (N₁ : ℝ) ≤ β * Δ ^ 2 := le_trans (by exact_mod_cast le_max_left _ _) hM
  have hM2 : (25000 : ℝ) ≤ β * Δ ^ 2 := le_trans (by exact_mod_cast le_max_right N₁ 25000) hM
  have hΔ2 : Δ ≤ 1 / (N₁ + 1) := hΔ1.trans (one_div_le_one_div_of_le (by positivity)
    (by gcongr; exact le_max_left _ _))
  have hΔ3 : Δ ≤ 1 / 100 := hΔ1.trans (one_div_le_one_div_of_le (by positivity) (by
    have : (25000 : ℝ) ≤ (max N₁ 25000 : ℕ) := by exact_mod_cast le_max_right N₁ 25000
    linarith))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hΔ0 : 0 < Δ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 8 * m) h
    linarith [pi_pos]
  have hU : 0 < massUnit β Δ := by rw [massUnit]; positivity
  obtain ⟨ρ, hρ, hsep⟩ := exists_sep (dirs m Δ)
  refine ⟨ρ, hρ, massUnit β Δ * e, by positivity, fun w => ?_⟩
  let κ : Fin m × Fin 3 → Bool := fun g => kind (w g.1) g.2
  let lo : (Fin m × Fin 3) × Fin 3 → ℝ := fun z => root (κ z.1) z.2 - r (κ z.1)
  let hi : (Fin m × Fin 3) × Fin 3 → ℝ := fun z => root (κ z.1) z.2 + r (κ z.1)
  have mem_box : ∀ {x}, x ∈ Icc lo hi ↔ ∀ g c, |x (g, c) - root (κ g) c| ≤ r (κ g) := by
    intro x
    simp only [mem_Icc, Pi.le_def, lo, hi]
    constructor
    · rintro ⟨h1, h2⟩ g c
      have := h1 (g, c); have := h2 (g, c)
      rw [abs_le]; constructor <;> linarith
    · intro h
      constructor <;> rintro ⟨g, c⟩ <;> have := abs_le.1 (h g c) <;> simp only <;> linarith
  have scale : ∀ x ∈ Icc lo hi, Scale 5 β Δ m (extW hm w) (extX hm x) := fun x hx =>
    scale_of_near hm hΔ hM2 hΔ3 w fun g c => (mem_box.1 hx g c).trans (hrρ _)
  have hext : ∀ x (g : Fin m × Fin 3), extX hm x ((g.1 : ℕ) : ℤ) g.2 = fun c => x (g, c) := by
    intro x g; funext c; simp only [extX, idx_natCast]
  refine ⟨lo, hi, ?_, scale⟩
  refine
    { hq := by linarith
      hρ := hρ
      hε := by positivity
      hlo := fun z => by have := hr0 (κ z.1); simp only [lo, hi]; linarith
      norm := fun u hu => by obtain ⟨j, -, rfl⟩ := mem_dirs.1 hu; exact norm_dir _
      neg := fun u hu => neg_mem_dirs hΔ hu
      nonempty := ⟨_, mem_dirs.2 ⟨0, by omega, rfl⟩⟩
      sep := hsep
      cont := ?_
      even := fun x hx u _ => (scale x hx).between.supp_neg (fun y hy => (scale x hx).neg_mem hy) u
      between := fun x hx => by rw [(scale x hx).polyF_supp]; exact (scale x hx).between
      attained := fun x hx u _ => by rw [(scale x hx).polyF_supp]
      contT := ?_
      self := ?_
      fixed := ?_ }
  · intro u _ x₀ hx₀
    refine tendsto_of_seq_tendsto fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := tendsto_nhdsWithin_iff.1 hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx2
    rw [← tendsto_add_atTop_iff_nat N]
    refine supp_tendsto (fun n => (scale _ (hN (n + N) (by omega))).between)
      (scale x₀ hx₀).between (conv_bodyPl (scale x₀ hx₀) fun j => ?_) u
    have := (continuous_hval (β := β) (Δ := Δ) (W := extW hm w) (X := extX hm)
      (fun k i c => continuous_apply _) j).tendsto x₀
    exact this.comp ((tendsto_add_atTop_iff_nat N).2 hx1)
  · intro x y x₀ y₀ hx hy
    refine tendsto_pi_nhds.2 fun z => ?_
    simp only [corr]
    refine ((tendsto_pi_nhds.1 hx) z).sub ?_
    refine (((continuous_apply z.2).comp (continuous_invLin (kind (w z.1.1) z.1.2))).tendsto
      (fun c => vals β Δ w x₀ y₀ z.1 c - 1)).comp (tendsto_pi_nhds.2 fun c => ?_)
    refine Tendsto.sub_const ?_ 1
    simp only [vals]
    split_ifs
    · exact (hy _ (nrmOf_mem Δ w z.1 c)).div_const _
    · exact ((tendsto_pi_nhds.1 hx) _).add_const _
  · intro x hx y hy
    have S := scale x hx
    rw [mem_box]
    intro g c
    refine hbox (κ g) (fun c => x (g, c)) (vals β Δ w x y g) (mem_box.1 hx g) (fun c => ?_) c
    have h1 := hN₁ β Δ m _ _ S hM1 hΔ2 ((g.1 : ℕ) : ℤ) g.2 c
    rw [hext, extW_nat] at h1
    have h2 : |vals β Δ w x y g c - mass p β Δ (extW hm w) (extX hm x) ((g.1 : ℕ) : ℤ) g.2 c| ≤
        e := by
      by_cases hv : Valid (w g.1) g.2 c
      · have hlt := offs_lt (w g.1) g.2 c
        have hg := g.1.2
        have h3 := S.group_mass p ((g.1 : ℕ) : ℤ) g.2 c (by rwa [extW_nat])
          ⟨8 * (g.1 : ℕ) + offs (w g.1) g.2 c, by omega⟩ (by rw [extW_nat]; push_cast; rfl)
        have h4 := hy _ (nrmOf_mem Δ w g c)
        rw [S.polyF_supp] at h4
        simp only at h3
        rw [nrmOf, h3] at h4
        rw [vals, if_pos hv, nrmOf]
        rw [← abs_of_pos hU, ← abs_of_pos he0, ← abs_mul, abs_of_pos (mul_pos hU he0)] at h4
        rw [abs_of_pos hU] at h4
        refine le_of_mul_le_mul_left ?_ hU
        refine le_trans (le_of_eq ?_) h4
        rw [← abs_of_pos hU, ← abs_mul, abs_of_pos hU, mul_sub, mul_div_cancel₀ _ hU.ne']
      · have hc : c = 1 ∧ kind (w g.1) g.2 = false := by
          unfold Valid at hv; push Not at hv; simpa using hv
        obtain ⟨rfl, hk⟩ := hc
        rw [vals, if_neg hv]
        simp only [mass, extW_nat, hk, hext]
        simp [he0.le]
    refine le_trans ?_ (he1 (κ g))
    calc _ ≤ |vals β Δ w x y g c - mass p β Δ (extW hm w) (extX hm x) ((g.1 : ℕ) : ℤ) g.2 c| +
          |mass p β Δ (extW hm w) (extX hm x) ((g.1 : ℕ) : ℤ) g.2 c -
            limitMass (κ g) (fun c => x (g, c)) c| := abs_sub_le _ _ _
      _ ≤ e + e := add_le_add h2 h1
  · intro x _ y hyn hT u hu
    have h1 : ∀ g, vals β Δ w x y g = 1 := by
      intro g
      have h2 : invLin (κ g) (fun c => vals β Δ w x y g c - 1) = 0 := by
        funext c
        have := congrFun hT (g, c)
        simp only [corr] at this
        simp only [Pi.zero_apply, κ]
        linarith
      funext c
      have := congrFun (invLin_eq_zero h2) c
      simp only [Pi.zero_apply] at this
      simp only [Pi.one_apply]; linarith
    obtain ⟨g, c, hv, h⟩ := exists_nrmOf hΔ w hu
    have h2 := congrFun (h1 g) c
    rw [vals, if_pos hv, Pi.one_apply, div_eq_one_iff_eq hU.ne'] at h2
    rcases h with h | h
    · rwa [h] at h2
    · rwa [h, hyn u hu] at h2

end PlanarPacking
