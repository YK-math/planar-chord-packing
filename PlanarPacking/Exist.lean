module
public import PlanarPacking.Uniform
public import PlanarPacking.Cont
public import PlanarPacking.Brouwer

/-!
# Existence of a polygon with equal edge masses for every word
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real

/-- Reduction of a block index modulo `m`. -/
def idx {m : ℕ} (hm : 0 < m) (k : ℤ) : Fin m :=
  ⟨(k % m).toNat, by
    have h1 : 0 ≤ k % m := Int.emod_nonneg _ (by omega)
    have h2 : k % m < m := Int.emod_lt_of_pos _ (by omega)
    omega⟩

theorem idx_add {m : ℕ} (hm : 0 < m) (k : ℤ) : idx hm (k + m) = idx hm k := by
  simp [idx]

theorem idx_natCast {m : ℕ} (hm : 0 < m) (k : Fin m) : idx hm ((k : ℕ) : ℤ) = k := by
  ext
  have : (((k : ℕ) : ℤ) % m) = (k : ℕ) := Int.emod_eq_of_lt (by omega) (by have := k.2; omega)
  simp only [idx, this, Int.toNat_natCast]

/-- The periodic extension of a word. -/
def extW {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) (k : ℤ) : Bool := w (idx hm k)

/-- The periodic extension of the parameters. -/
def extX {m : ℕ} (hm : 0 < m) (x : (Fin m × Fin 3) × Fin 3 → ℝ) (k : ℤ) (i c : Fin 3) : ℝ :=
  x ((idx hm k, i), c)

theorem root_bounds (κ : Bool) : |root κ 0| ≤ 9 / 2 ∧ root κ 1 = 0 ∧
    (κ = true → root κ 2 = 1) ∧ root κ 2 ≤ 1 := by
  have h1 : log 64 ≤ 9 / 2 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := exp_one_gt_d9
    have e : exp (9 / 2) = exp 1 ^ 4 * exp (1 / 2) := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have h2 : (3 / 2 : ℝ) ≤ exp (1 / 2) := by linarith [add_one_le_exp (1 / 2 : ℝ)]
    have h3 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := by gcongr; linarith
    rw [e]
    calc (64 : ℝ) ≤ 2.7 ^ 4 * (3 / 2) := by norm_num
      _ ≤ _ := by gcongr
  have h2 : log 24 ≤ log 64 := log_le_log (by norm_num) (by norm_num)
  have h3 : 0 ≤ log 64 := log_nonneg (by norm_num)
  have h4 : 0 ≤ log 24 := log_nonneg (by norm_num)
  cases κ
  · refine ⟨?_, by simp [root], by simp, by simp [root]⟩
    simp only [root, Matrix.cons_val_zero, abs_neg, abs_of_nonneg h3, h1]
  · refine ⟨?_, by simp [root], by simp [root], by simp [root]⟩
    simp only [root, Matrix.cons_val_zero]
    rw [abs_le]; constructor <;> linarith

/-- For every word there is a polygon with normalised edge masses all equal to one. -/
theorem exists_equal_masses (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 200) :
    ∃ N : ℕ, ∀ (β Δ : ℝ) (m : ℕ) (hm : 0 < m), 8 * m * Δ = π → N ≤ β * Δ ^ 2 →
      Δ ≤ 1 / (N + 1) → ∀ w : Fin m → Bool, ∃ X : ℤ → Fin 3 → Fin 3 → ℝ,
        Scale 5 β Δ m (extW hm w) X ∧ (∀ k i c, mass p β Δ (extW hm w) X k i c = 1) ∧
        ∀ k i c, |X k i c - root (kind (extW hm w k) i) c| ≤ ρ := by
  choose r hr0 hrρ ε hε hbox using fun κ => exists_box κ hρ
  obtain ⟨N₁, hN₁⟩ := uniform_mass p 5 (ε := min (ε false) (ε true)) (lt_min (hε _) (hε _))
  refine ⟨max N₁ 25000, fun β Δ m hm hΔ hM hΔ1 w => ?_⟩
  have hM1 : (N₁ : ℝ) ≤ β * Δ ^ 2 := le_trans (by exact_mod_cast le_max_left _ _) hM
  have hM2 : (25000 : ℝ) ≤ β * Δ ^ 2 := le_trans (by exact_mod_cast le_max_right N₁ 25000) hM
  have hΔ2 : Δ ≤ 1 / (N₁ + 1) := hΔ1.trans (one_div_le_one_div_of_le (by positivity)
    (by gcongr; exact le_max_left _ _))
  have hΔ3 : Δ ≤ 1 / 100 := hΔ1.trans (one_div_le_one_div_of_le (by positivity) (by
    have : (25000 : ℝ) ≤ (max N₁ 25000 : ℕ) := by exact_mod_cast le_max_right N₁ 25000
    linarith))
  set W := extW hm w with hW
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
  have near : ∀ x ∈ Icc lo hi, ∀ k i c, |extX hm x k i c - root (kind (W k) i) c| ≤ ρ :=
    fun x hx k i c => (mem_box.1 hx (idx hm k, i) c).trans (hrρ _)
  have scale : ∀ x ∈ Icc lo hi, Scale 5 β Δ m W (extX hm x) := by
    intro x hx
    have hn := near x hx
    refine ⟨by norm_num, hm, hΔ, hΔ3, by linarith, fun k => ?_, fun k => ?_, fun k i => ?_,
      fun k i => ?_, fun k i => ?_, fun k i => ?_⟩
    · simp only [hW, extW, idx_add]
    · funext i c; simp only [extX, idx_add]
    · have h1 := abs_le.1 (hn k i 0)
      have h2 := abs_le.1 (root_bounds (kind (W k) i)).1
      rw [abs_le]; constructor <;> linarith
    · have h1 := hn k i 1
      rw [(root_bounds (kind (W k) i)).2.1, sub_zero] at h1
      exact h1.trans hρ1
    · by_cases h : kind (W k) i = true
      · left
        have h1 := abs_le.1 (hn k i 2)
        rw [(root_bounds (kind (W k) i)).2.2.1 h] at h1
        linarith
      · right; simpa using h
    · have h1 := abs_le.1 (hn k i 2)
      have h2 := (root_bounds (kind (W k) i)).2.2.2
      linarith
  let F : ((Fin m × Fin 3) × Fin 3 → ℝ) → Fin m × Fin 3 → Fin 3 → ℝ := fun x g c =>
    mass p β Δ W (extX hm x) ((g.1 : ℕ) : ℤ) g.2 c
  have hWk : ∀ g : Fin m × Fin 3, kind (W ((g.1 : ℕ) : ℤ)) g.2 = κ g := fun g => by
    simp only [hW, extW, idx_natCast, κ]
  let f : ((Fin m × Fin 3) × Fin 3 → ℝ) → ((Fin m × Fin 3) × Fin 3 → ℝ) := fun x z =>
    x z - invLin (κ z.1) (fun c => F x z.1 c - 1) z.2
  have hFc : ∀ g c, ContinuousOn (fun x => F x g c) (Icc lo hi) := by
    intro g c
    exact continuousOn_mass (X := extX hm) p (fun k i c => continuous_apply _) scale _
      ⟨by omega, by have := g.1.2; omega⟩ _ _
  have hf : ContinuousOn f (Icc lo hi) := by
    refine continuousOn_pi.2 fun z => ?_
    refine (continuous_apply z).continuousOn.sub ?_
    have h1 : ContinuousOn (fun x => fun c => F x z.1 c - 1) (Icc lo hi) :=
      continuousOn_pi.2 fun c => (hFc z.1 c).sub continuousOn_const
    exact ((continuous_apply z.2).comp (continuous_invLin (κ z.1))).comp_continuousOn h1
  have hab : lo ≤ hi := fun z => by have := hr0 (κ z.1); simp only [lo, hi]; linarith
  have hself : ∀ x ∈ Icc lo hi, f x ∈ Icc lo hi := by
    intro x hx
    rw [mem_box]
    intro g c
    refine hbox (κ g) (fun c => x (g, c)) (F x g) (mem_box.1 hx g) (fun c => ?_) c
    have h1 := hN₁ β Δ m W (extX hm x) (scale x hx) hM1 hΔ2 ((g.1 : ℕ) : ℤ) g.2 c
    rw [hWk] at h1
    have e : extX hm x ((g.1 : ℕ) : ℤ) g.2 = fun c => x (g, c) := by
      funext c; simp only [extX, idx_natCast]
    rw [e] at h1
    refine h1.trans ?_
    cases κ g
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨x, hx, hfx⟩ := brouwer_box hab hf hself
  refine ⟨extX hm x, scale x hx, fun k i c => ?_, near x hx⟩
  have h1 : F x (idx hm k, i) = 1 := by
    have h2 : invLin (κ (idx hm k, i)) (fun c => F x (idx hm k, i) c - 1) = 0 := by
      funext c
      have := congrFun hfx ((idx hm k, i), c)
      simp only [f] at this
      simpa using this
    have h3 := invLin_eq_zero h2
    funext c
    have := congrFun h3 c
    simp only [Pi.zero_apply] at this
    simp only [Pi.one_apply]; linarith
  have h2 : mass p β Δ W (extX hm x) k i c =
      mass p β Δ W (extX hm x) (((idx hm k : Fin m) : ℕ) : ℤ) i c := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, k = (((idx hm k : Fin m) : ℕ) : ℤ) + m * n := by
      refine ⟨k / m, ?_⟩
      have h1 : 0 ≤ k % m := Int.emod_nonneg _ (by omega)
      have := Int.emod_add_mul_ediv k m
      simp only [idx]
      omega
    conv_lhs => rw [hn]
    exact (scale x hx).mass_period p _ _ _ _
  rw [h2]
  exact congrFun h1 c

end PlanarPacking
