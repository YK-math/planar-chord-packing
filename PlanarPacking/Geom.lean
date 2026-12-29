module
public import PlanarPacking.Words
public import PlanarPacking.Root

/-!
# The polygon of a block word

All angles are measured in units of `Δ`, with `8 m Δ = π`.  The word `W` and the parameters `X`
are functions on `ℤ`, of period `m` in the block index.
-/
@[expose] public section
namespace PlanarPacking
open Real

/-- The group which contains the normal in position `r` of a block. -/
def grp : Bool → ℕ → Fin 3
  | false, r => if r < 2 then 0 else if r < 5 then 1 else 2
  | true, r => if r < 3 then 0 else if r < 5 then 1 else 2

/-- `true` for a group of three normals. -/
def kind : Bool → Fin 3 → Bool
  | false => ![false, true, true]
  | true => ![true, false, true]

/-- Centre of a group in units of `Δ`. -/
noncomputable def ctr (W : ℤ → Bool) (k : ℤ) (i : Fin 3) : ℝ := 8 * k + centreOff (W k) i / 2

/-- Height of the edge of a group in position `p`. -/
noncomputable def height (β Δ : ℝ) (x : Fin 3 → ℝ) (p : ℝ) : ℝ :=
  (1 + x 0 / β) * cos ((p - x 1) * Δ) - if p = 0 then x 2 / β else 0

/-- Position of the normal `j` in its group. -/
noncomputable def pos (W : ℤ → Bool) (j : ℤ) : ℝ :=
  j - ctr W (j / 8) (grp (W (j / 8)) (j % 8).toNat)

/-- The support number attached to the normal of angle `j Δ`. -/
noncomputable def hval (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (j : ℤ) : ℝ :=
  height β Δ (X (j / 8) (grp (W (j / 8)) (j % 8).toNat)) (pos W j)

/-- The polygon, in Cartesian coordinates. -/
def body (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {y | ∀ j : ℤ, y.1 * cos (j * Δ) + y.2 * sin (j * Δ) ≤ hval β Δ W X j}

/-- The conditions on the scales and on the parameters. -/
structure Scale (B β Δ : ℝ) (m : ℕ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) : Prop where
  hB : 1 ≤ B
  hm : 0 < m
  hΔ : 8 * m * Δ = π
  hΔ1 : Δ ≤ 1 / 100
  hM : 1000 * (4 * B + 5) ≤ β * Δ ^ 2
  hW : ∀ k, W (k + m) = W k
  hX : ∀ k, X (k + m) = X k
  hb : ∀ k i, |X k i 0| ≤ B
  hs : ∀ k i, |X k i 1| ≤ 1 / 200
  ht : ∀ k i, 0 ≤ X k i 2 ∨ kind (W k) i = false
  ht2 : ∀ k i, X k i 2 ≤ 2

namespace Scale
variable {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
  (S : Scale B β Δ m W X)
include S

theorem Δpos : 0 < Δ := by
  have h1 := S.hΔ
  have h2 : (0 : ℝ) < 8 * m := by have := S.hm; positivity
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos h2.le h
  linarith [pi_pos]

theorem βlarge : 1000 * (4 * B + 5) ≤ β := by
  have h1 := S.hM; have h2 := S.Δpos; have h3 := S.hΔ1; have h4 := S.hB
  have h5 : Δ ^ 2 ≤ 1 := pow_le_one₀ h2.le (by linarith)
  have h6 : 0 < β := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg Δ)
    linarith
  have := mul_le_mul_of_nonneg_left h5 h6.le
  linarith

theorem adm (k : ℤ) (i : Fin 3) :
    Admissible B (halfSpan (kind (W k) i)) β Δ (X k i 0) (X k i 1)
      (cut (kind (W k) i) (X k i 2)) := by
  have hB := S.hB
  have h1 := S.ht k i
  have h2 := S.ht2 k i
  refine ⟨hB, ?_, ?_, S.βlarge, S.Δpos, S.hΔ1, by linarith [S.hM], S.hb k i, S.hs k i, ?_, ?_⟩
  all_goals
    generalize kind (W k) i = κ at *
    cases κ <;> simp [halfSpan, cut] at * <;> norm_num <;> assumption

/-- The parameter `1 / β` is small compared with `Δ²`. -/
theorem invβ : (4 * B + 5) / β ≤ Δ ^ 2 / 1000 := by
  have h := (S.adm 0 0).pos
  rw [div_le_iff₀ h]
  linarith [S.hM]

theorem hval_period (j : ℤ) : hval β Δ W X (j + 8 * m) = hval β Δ W X j := by
  have h1 : (j + 8 * m) / 8 = j / 8 + m := by omega
  have h2 : (j + 8 * m) % 8 = j % 8 := by omega
  simp only [hval, pos, ctr, h1, h2, S.hW, S.hX]
  congr 1
  push_cast
  ring

theorem hval_period_int (j n : ℤ) : hval β Δ W X (j + 8 * m * n) = hval β Δ W X j := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← S.hval_period (j + 8 * m * n)]
    congr 1; ring
  | pred n ih =>
    rw [← ih, ← S.hval_period (j + 8 * m * (-n - 1))]
    congr 1; ring

end Scale

theorem groupSize_le (b : Bool) (i : Fin 3) : groupSize b i ≤ 3 := by revert b i; decide

/-- The normals of the group `(k, i)`. -/
theorem hval_group (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i : Fin 3)
    (r : ℕ) (hr : r < groupSize (W k) i) :
    hval β Δ W X (8 * k + (groupStart (W k) i + r : ℕ)) =
      height β Δ (X k i) (r - ((groupSize (W k) i : ℝ) - 1) / 2) := by
  have h0 : ∀ (b : Bool) (i : Fin 3) (r : ℕ), r < groupSize b i →
      groupStart b i + r < 8 ∧ grp b (groupStart b i + r) = i := by
    intro b i r hr
    have : r < 3 := lt_of_lt_of_le hr (groupSize_le b i)
    interval_cases r <;> revert b i <;> decide
  obtain ⟨h1, h2⟩ := h0 (W k) i r hr
  generalize hq : groupStart (W k) i + r = q at h1 h2
  have h3 : (8 * k + (q : ℤ)) / 8 = k := by omega
  have h4 : ((8 * k + (q : ℤ)) % 8).toNat = q := by omega
  simp only [hval, pos, h3, h4, h2, ctr]
  congr 1
  have h5 := centreOff_eq (W k) i
  have h6 : 1 ≤ groupSize (W k) i := by omega
  have h7 : (centreOff (W k) i : ℝ) = 2 * groupStart (W k) i + ((groupSize (W k) i : ℝ) - 1) := by
    rw [h5]; push_cast [Nat.cast_sub h6]; ring
  rw [h7, ← hq]
  push_cast
  ring

/-- Every normal belongs to a group. -/
theorem exists_group (W : ℤ → Bool) (j : ℤ) : ∃ (k : ℤ) (i : Fin 3) (r : ℕ),
    r < groupSize (W k) i ∧ j = 8 * k + (groupStart (W k) i + r : ℕ) := by
  have h0 : ∀ (b : Bool) (q : ℕ), q < 8 → ∃ i : Fin 3, groupStart b i ≤ q ∧
      q < groupStart b i + groupSize b i := by
    intro b q hq
    interval_cases q <;> revert b <;> decide
  obtain ⟨i, h1, h2⟩ := h0 (W (j / 8)) (j % 8).toNat (by omega)
  refine ⟨j / 8, i, (j % 8).toNat - groupStart (W (j / 8)) i, by omega, ?_⟩
  rw [Nat.add_sub_cancel' h1]
  omega

theorem size_eq (b : Bool) (i : Fin 3) : ((groupSize b i : ℝ) - 1) / 2 = halfSpan (kind b i) := by
  cases b <;> fin_cases i <;> simp [groupSize, halfSpan, kind] <;> norm_num

end PlanarPacking
