module
public import PlanarPacking.Exist
public import PlanarPacking.Main
public import PlanarPacking.General

/-!
# The masses of the normals, indexed by the groups
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

/-- The position in its block of the left, central or right normal of a group. -/
def offs (b : Bool) (i c : Fin 3) : ℕ := groupStart b i + ![0, 1, groupSize b i - 1] c

/-- The central normal exists only in the groups with three normals. -/
def Valid (b : Bool) (i c : Fin 3) : Prop := c = 1 → kind b i = true

instance (b : Bool) (i c : Fin 3) : Decidable (Valid b i c) := by unfold Valid; infer_instance

theorem offs_lt (b : Bool) (i c : Fin 3) : offs b i c < 8 := by revert b i c; decide

theorem exists_offs (b : Bool) (q : Fin 8) : ∃ i c, Valid b i c ∧ offs b i c = q := by
  revert b q; decide

theorem offs_real (W : ℤ → Bool) (k : ℤ) (i c : Fin 3) (h : Valid (W k) i c) :
    ((8 * k + (offs (W k) i c : ℕ) : ℤ) : ℝ) = ctr W k i + ![-hsp W k i, 0, hsp W k i] c := by
  unfold Valid at h
  simp only [ctr, hsp, offs]
  generalize W k = b at *
  push_cast
  cases b <;> fin_cases i <;> fin_cases c <;>
    simp [kind, halfSpan, centreOff, groupStart, groupSize] at h ⊢ <;> norm_num <;> ring

theorem offs_hval (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i c : Fin 3)
    (h : Valid (W k) i c) : hval β Δ W X (8 * k + (offs (W k) i c : ℕ)) =
      height β Δ (X k i) (![-hsp W k i, 0, hsp W k i] c) := by
  have h1 : ![0, 1, groupSize (W k) i - 1] c < groupSize (W k) i := by
    unfold Valid at h
    generalize W k = b at *
    revert b i c; decide
  have h2 := offs_real W k i c h
  have h3 := ctr_add W k i (![0, 1, groupSize (W k) i - 1] c)
  rw [offs, hval_group β Δ W X k i _ h1, size_eq]
  rw [offs, h3] at h2
  congr 1
  simp only [hsp] at h2 ⊢
  linarith

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

theorem massUnit_pos : 0 < massUnit β Δ := by
  have := (S.adm 0 0).pos
  have := S.Δpos
  rw [massUnit]; positivity

theorem group_mass (p : ℝ) (k : ℤ) (i c : Fin 3) (hv : Valid (W k) i c) (j : Fin (16 * m))
    (hj : ((j : ℕ) : ℤ) = 8 * k + (offs (W k) i c : ℕ)) :
    (chordMeasure p (β + 3) (bodyPl β Δ m W X)).real {dir (((j : ℕ) : ℝ) * Δ)} =
      massUnit β Δ * mass p β Δ W X k i c := by
  have hinj := dir_injOn S.hm S.hΔ
  have h1 : chordMeasure p (β + 3) (bodyPl β Δ m W X) {dir (((j : ℕ) : ℝ) * Δ)} =
      ∫⁻ y in edge (fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ))
        (fun j => hval β Δ W X (j : ℕ)) j,
      ENNReal.ofReal (hval β Δ W X (j : ℕ) ^ (1 - p)) *
        (2 * potential (β + 3) (bodyPl β Δ m W X) y) ∂μH[1] := by
    rw [bodyPl, chordMeasure_poly p (β + 3) (fun _ => norm_dir _) hinj fun j => S.hval_pos _,
      Measure.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have : dir (((j' : ℕ) : ℝ) * Δ) ≠ dir (((j : ℕ) : ℝ) * Δ) := fun h => hne (hinj h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have A := S.adm k i
  have L := S.localHyp k i
  have hpos := S.hval_pos (j : ℕ)
  have hreal : ((j : ℕ) : ℝ) = ctr W k i + ![-hsp W k i, 0, hsp W k i] c := by
    rw [← offs_real W k i c hv, ← hj]; simp
  have hval' := offs_hval β Δ W X k i c hv
  rw [← hj] at hval'
  have hne : hsp W k i ≠ 0 := by rcases hsp_cases W k i with h | h <;> rw [h] <;> norm_num
  have fin : ∀ {a I : ℝ}, 0 < a → 0 ≤ I →
      (ENNReal.ofReal (massUnit β Δ * (a ^ (1 - p) * I))).toReal =
        massUnit β Δ * (a ^ (1 - p) * I) := fun ha hI =>
    ENNReal.toReal_ofReal (mul_nonneg S.massUnit_pos.le (mul_nonneg (rpow_nonneg ha.le _) hI))
  have hI : ∀ (R τ κ : ℝ) K, 0 ≤ ∫ z, integrand β Δ R τ κ K z := fun R τ κ K =>
    integral_nonneg fun z => integrand_nonneg _ _ _ _ _ _ _
  rw [measureReal_def, h1]
  fin_cases c
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hreal hval'
    rw [height, if_neg (neg_ne_zero.2 hne)] at hval'
    rw [S.edge_mass p k i j (-hsp W k i) 0 hreal hval' fun z => dom_left A L z,
      fin (by rw [← hval']; exact hpos) (hI _ _ _ _)]
    simp [mass]
  · have hκ : kind (W k) i = true := hv rfl
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hreal hval'
    rw [height, if_pos rfl] at hval'
    rw [S.edge_mass p k i j 0 (X k i 2 / β) hreal hval' fun z => by
        have h1 := dom_central A L z
        rw [hκ] at h1
        simpa [cut] using h1,
      fin (by rw [← hval']; exact hpos) (hI _ _ _ _)]
    simp [mass, hκ]
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at hreal hval'
    rw [height, if_neg hne] at hval'
    rw [S.edge_mass p k i j (hsp W k i) 0 hreal hval' fun z => dom_right A L z,
      fin (by rw [← hval']; exact hpos) (hI _ _ _ _)]
    simp [mass]

end Scale

/-- The normal of an entry of the parameter vector. -/
noncomputable def nrmOf {m : ℕ} (Δ : ℝ) (w : Fin m → Bool) (g : Fin m × Fin 3) (c : Fin 3) :
    Plane := dir (((8 * (g.1 : ℕ) + offs (w g.1) g.2 c : ℕ) : ℝ) * Δ)

/-- The equally spaced directions. -/
noncomputable def dirs (m : ℕ) (Δ : ℝ) : Finset Plane := by
  classical exact Finset.univ.image fun j : Fin (16 * m) => dir (((j : ℕ) : ℝ) * Δ)

theorem mem_dirs {m : ℕ} {Δ : ℝ} {u : Plane} :
    u ∈ dirs m Δ ↔ ∃ j : ℕ, j < 16 * m ∧ dir ((j : ℝ) * Δ) = u := by
  simp only [dirs, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => ⟨j, j.2, h⟩, fun ⟨j, h1, h2⟩ => ⟨⟨j, h1⟩, h2⟩⟩

theorem nrmOf_mem {m : ℕ} (Δ : ℝ) (w : Fin m → Bool) (g : Fin m × Fin 3) (c : Fin 3) :
    nrmOf Δ w g c ∈ dirs m Δ := by
  refine mem_dirs.2 ⟨_, ?_, rfl⟩
  have := offs_lt (w g.1) g.2 c
  have := g.1.2
  omega

theorem dir_add_pi (θ : ℝ) : dir (θ + π) = -dir θ := by
  ext i; fin_cases i <;> simp [dir, cos_add_pi, sin_add_pi]

theorem neg_mem_dirs {m : ℕ} {Δ : ℝ} (hΔ : 8 * m * Δ = π) {u : Plane} (h : u ∈ dirs m Δ) :
    -u ∈ dirs m Δ := by
  obtain ⟨j, hj, rfl⟩ := mem_dirs.1 h
  rcases Nat.lt_or_ge j (8 * m) with h1 | h1
  · refine mem_dirs.2 ⟨j + 8 * m, by omega, ?_⟩
    rw [← dir_add_pi, ← hΔ]; congr 1; push_cast; ring
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine mem_dirs.2 ⟨l, by omega, ?_⟩
    have : dir (((8 * m + l : ℕ) : ℝ) * Δ) = -dir (l * Δ) := by
      rw [← dir_add_pi, ← hΔ]; congr 1; push_cast; ring
    rw [this, neg_neg]

/-- Every direction is, up to the sign, the normal of an entry. -/
theorem exists_nrmOf {m : ℕ} {Δ : ℝ} (hΔ : 8 * m * Δ = π) (w : Fin m → Bool) {u : Plane}
    (h : u ∈ dirs m Δ) : ∃ g c, Valid (w g.1) g.2 c ∧ (nrmOf Δ w g c = u ∨ nrmOf Δ w g c = -u) := by
  have key : ∀ l, l < 8 * m → ∃ g c, Valid (w g.1) g.2 c ∧ nrmOf Δ w g c = dir ((l : ℝ) * Δ) := by
    intro l hl
    let k : Fin m := ⟨l / 8, by omega⟩
    obtain ⟨i, c, h1, h2⟩ := exists_offs (w k) ⟨l % 8, by omega⟩
    refine ⟨(k, i), c, h1, ?_⟩
    simp only [nrmOf]
    rw [h2]
    congr 3
    simp only [k]; omega
  obtain ⟨j, hj, rfl⟩ := mem_dirs.1 h
  rcases Nat.lt_or_ge j (8 * m) with h1 | h1
  · obtain ⟨g, c, h2, h3⟩ := key j h1
    exact ⟨g, c, h2, Or.inl h3⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨g, c, h2, h3⟩ := key l (by omega)
    refine ⟨g, c, h2, Or.inr ?_⟩
    rw [h3]
    have : dir (((8 * m + l : ℕ) : ℝ) * Δ) = -dir (l * Δ) := by
      rw [← dir_add_pi, ← hΔ]; congr 1; push_cast; ring
    rw [this, neg_neg]

end PlanarPacking
