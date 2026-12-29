module
public import PlanarPacking.Support
public import PlanarPacking.Polygon

/-!
# Finite families of half-planes and measures with finite support
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

/-- The polygon with normals in a finite set. -/
def polyF (W : Finset Plane) (H : Plane → ℝ) : Set Plane := {y | ∀ w ∈ W, ⟪y, w⟫ ≤ H w}

theorem polyF_eq (W : Finset Plane) (H : Plane → ℝ) :
    polyF W H = poly (fun w : W => (w : Plane)) (fun w => H w) := by
  ext y; simp [polyF, poly]

theorem polyF_atom (p q : ℝ) {W : Finset Plane} {H : Plane → ℝ} (hW : ∀ w ∈ W, ‖w‖ = 1)
    (hH : ∀ w ∈ W, 0 < H w) :
    chordMeasure p q (polyF W H) (W : Set Plane)ᶜ = 0 ∧
      ∀ w ∈ W, (∀ y ∈ polyF W H, ⟪y, w⟫ < H w) → chordMeasure p q (polyF W H) {w} = 0 := by
  rw [polyF_eq, chordMeasure_poly p q (fun w : W => hW w w.2) Subtype.val_injective
    fun w : W => hH w w.2]
  constructor
  · rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Measure.smul_apply, dirac_apply' _ W.finite_toSet.measurableSet.compl]
    simp
  · intro w hw h
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Measure.smul_apply, dirac_apply' _ (measurableSet_singleton w)]
    by_cases hv : (v : Plane) = w
    · have he : edge (fun w : W => (w : Plane)) (fun w => H w) v = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨h1, h2⟩
        have := h y h1
        simp only [hv] at h2
        linarith
      rw [he]; simp
    · simp [hv]

theorem conv_polyF {W : Finset Plane} {H : ℕ → Plane → ℝ} {H₀ : Plane → ℝ}
    (h0 : ∀ w ∈ W, 0 < H₀ w) (h : ∀ w ∈ W, Tendsto (fun n => H n w) atTop (𝓝 (H₀ w))) :
    Conv (fun n => polyF W (H n)) (polyF W H₀) := by
  intro t ht
  have h1 : ∀ w ∈ W, ∀ᶠ n in atTop, t * H₀ w < H n w ∧ t * H n w < H₀ w := by
    intro w hw
    have hlt : t * H₀ w < H₀ w := mul_lt_of_lt_one_left (h0 w hw) ht.2
    exact ((h w hw).eventually (lt_mem_nhds hlt)).and
      (((h w hw).const_mul t).eventually (gt_mem_nhds hlt))
  filter_upwards [(Finset.eventually_all W).2 h1] with n hn
  constructor
  · rintro _ ⟨y, hy, rfl⟩ w hw
    simp only
    rw [real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left (hy w hw) ht.1.le).trans (hn w hw).1.le
  · rintro _ ⟨y, hy, rfl⟩ w hw
    simp only
    rw [real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left (hy w hw) ht.1.le).trans (hn w hw).2.le

theorem isClosed_polyF (W : Finset Plane) (H : Plane → ℝ) : IsClosed (polyF W H) := by
  rw [polyF_eq]; exact isClosed_poly

theorem convex_polyF (W : Finset Plane) (H : Plane → ℝ) : Convex ℝ (polyF W H) := by
  intro x hx y hy a b ha hb hab w hw
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hx w hw) ha
  have h2 := mul_le_mul_of_nonneg_left (hy w hw) hb
  calc _ ≤ a * H w + b * H w := add_le_add h1 h2
    _ = H w := by rw [← add_mul, hab, one_mul]

theorem Between.smul_mono {r R : ℝ} {A : Set Plane} (B : Between r R A) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : a • A ⊆ b • A := by
  rintro _ ⟨x, hx, rfl⟩
  rcases (ha.trans hab).eq_or_lt with h | h
  · have h0 : a = 0 := le_antisymm (h ▸ hab) ha
    exact ⟨x, hx, by simp only [h0, ← h]⟩
  · refine ⟨(a / b) • x, B.convex.smul_mem_of_zero_mem B.zero_mem hx
      ⟨by positivity, (div_le_one h).2 hab⟩, ?_⟩
    simp only [smul_smul, mul_div_cancel₀ _ h.ne']

theorem Between.weaken {r R : ℝ} {A : Set Plane} (B : Between r R A) : Between (r / 2) R A :=
  ⟨half_pos B.pos, B.convex, B.closed,
    (closedBall_subset_closedBall (by linarith [B.pos])).trans B.lower, B.upper⟩

/-- A closed convex set between `A / 2` and `A`. -/
theorem Between.of_sandwich {r R c : ℝ} {A K : Set Plane} (B : Between r R A) (hc : 1 / 2 ≤ c)
    (h1 : c • A ⊆ K) (h2 : K ⊆ A) (hK : Convex ℝ K) (hKc : IsClosed K) : Between (r / 2) R K := by
  refine ⟨half_pos B.pos, hK, hKc, fun x hx => ?_, h2.trans B.upper⟩
  refine h1 (B.smul_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) hc ?_)
  refine ⟨(2 : ℝ) • x, B.lower ?_, by simp [smul_smul]⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith

theorem conv_sandwich {r R : ℝ} {A K : ℕ → Set Plane} {A₀ : Set Plane} (B : ∀ n, Between r R (A n))
    (hA : Conv A A₀) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h1 : ∀ n, (1 - δ n) • A n ⊆ K n) (h2 : ∀ n, K n ⊆ A n) : Conv K A₀ := by
  intro t ht
  have hs : (1 + t) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hts : t / ((1 + t) / 2) < 1 := by rw [div_lt_one hs.1]; linarith [ht.2]
  have h3 : Tendsto (fun n => 1 - δ n) atTop (𝓝 1) := by simpa using hδ.const_sub 1
  filter_upwards [hA _ hs, hA t ht, h3.eventually (lt_mem_nhds hts)] with n a1 a2 a3
  constructor
  · have e : t • A₀ = (t / ((1 + t) / 2)) • (((1 + t) / 2) • A₀) := by
      rw [smul_smul, div_mul_cancel₀ _ hs.1.ne']
    rw [e]
    exact (smul_set_mono a1.1).trans (((B n).smul_mono (div_nonneg ht.1.le hs.1.le) a3.le).trans (h1 n))
  · exact (smul_set_mono (h2 n)).trans a2.2

theorem conv_smul {A : ℕ → Set Plane} {A₀ : Set Plane} (h : Conv A A₀) (c : ℝ) :
    Conv (fun n => c • A n) (c • A₀) := by
  intro t ht
  filter_upwards [h t ht] with n hn
  rw [smul_comm t c, smul_comm t c]
  exact ⟨smul_set_mono hn.1, smul_set_mono hn.2⟩

theorem conv_subset {A C : ℕ → Set Plane} {A₀ C₀ : Set Plane} (hA : Conv A A₀) (hC : Conv C C₀)
    (h : ∀ n, A n ⊆ C n) (hc : IsClosed C₀) : A₀ ⊆ C₀ := by
  intro y hy
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, (t * t) • y ∈ C₀ := by
    intro t ht
    obtain ⟨n, h1, h2⟩ := ((hA t ht).and (hC t ht)).exists
    rw [← smul_smul]
    exact h2.2 (smul_mem_smul_set (h n (h1.1 (smul_mem_smul_set hy))))
  have h2 : Tendsto (fun t : ℝ => (t * t) • y) (𝓝[<] 1) (𝓝 y) := by
    have h3 : Continuous fun t : ℝ => (t * t) • y := by fun_prop
    have := (h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  exact hc.mem_of_tendsto h2 (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht using h1 t ht)

/-- A hat function. -/
noncomputable def bump (ρ : ℝ) (u y : Plane) : ℝ := max 0 (1 - ‖y - u‖ / ρ)

theorem continuous_bump (ρ : ℝ) (u : Plane) : Continuous (bump ρ u) := by
  unfold bump; fun_prop

theorem bump_nonneg (ρ : ℝ) (u y : Plane) : 0 ≤ bump ρ u y := le_max_left _ _

theorem bump_abs {ρ : ℝ} (hρ : 0 < ρ) (u y : Plane) : |bump ρ u y| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg _ _ _)]
  refine max_le zero_le_one ?_
  have : 0 ≤ ‖y - u‖ / ρ := by positivity
  linarith

theorem bump_self (ρ : ℝ) (u : Plane) : bump ρ u u = 1 := by simp [bump]

theorem bump_far {ρ : ℝ} (hρ : 0 < ρ) {u y : Plane} (h : ρ ≤ ‖y - u‖) : bump ρ u y = 0 := by
  have : 1 ≤ ‖y - u‖ / ρ := by rwa [one_le_div hρ]
  exact max_eq_left (by linarith)

theorem bump_neg (ρ : ℝ) (u y : Plane) : bump ρ (-u) (-y) = bump ρ u y := by
  rw [bump, bump, ← neg_sub', norm_neg]

/-- The truncated distance to a finite set. -/
noncomputable def gap (U : Finset Plane) (y : Plane) : ℝ := min 1 (infDist y (U : Set Plane))

theorem continuous_gap (U : Finset Plane) : Continuous (gap U) :=
  continuous_const.min (continuous_infDist_pt _)

theorem gap_nonneg (U : Finset Plane) (y : Plane) : 0 ≤ gap U y := le_min zero_le_one infDist_nonneg

theorem gap_abs (U : Finset Plane) (y : Plane) : |gap U y| ≤ 1 := by
  rw [abs_of_nonneg (gap_nonneg _ _)]; exact min_le_left _ _

theorem gap_eq_zero {U : Finset Plane} (hU : U.Nonempty) {y : Plane} : gap U y = 0 ↔ y ∈ U := by
  have h := (U.finite_toSet.isClosed.mem_iff_infDist_zero (x := y) (by exact_mod_cast hU))
  rw [Finset.mem_coe] at h
  rw [h, gap]
  constructor
  · intro h1
    rcases min_choice 1 (infDist y (U : Set Plane)) with h2 | h2
    · rw [h2] at h1; norm_num at h1
    · rwa [h2] at h1
  · intro h1; rw [h1]; norm_num

section finite
variable {W : Finset Plane} {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem integral_of_support (h : μ (W : Set Plane)ᶜ = 0) (f : Plane → ℝ) :
    ∫ y, f y ∂μ = ∑ w ∈ W, μ.real {w} * f w := by
  have h1 : μ.restrict (W : Set Plane) = μ := restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact h)
  conv_lhs => rw [← h1]
  rw [setIntegral_finset]
  · rfl
  · rw [← biUnion_of_singleton (W : Set Plane), integrableOn_finite_biUnion W.finite_toSet]
    intro w _
    simp [measure_lt_top]

theorem eq_of_support (hμ : μ (W : Set Plane)ᶜ = 0) (hν : ν (W : Set Plane)ᶜ = 0)
    (h : ∀ w ∈ W, μ.real {w} = ν.real {w}) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_of_support hμ, integral_of_support hν]
  exact Finset.sum_congr rfl fun w hw => by rw [h w hw]

theorem atom_eq {ρ : ℝ} (hρ : 0 < ρ) (hW : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ρ ≤ ‖w - w'‖)
    (h : μ (W : Set Plane)ᶜ = 0) {w : Plane} (hw : w ∈ W) :
    ∫ y, bump ρ w y ∂μ = μ.real {w} := by
  rw [integral_of_support h, Finset.sum_eq_single w]
  · rw [bump_self, mul_one]
  · intro v hv hvw; rw [bump_far hρ (hW v hv w hw hvw), mul_zero]
  · intro h; exact absurd hw h

end finite

theorem exists_sep (W : Finset Plane) : ∃ ρ > 0, ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ρ ≤ ‖w - w'‖ := by
  classical
  rcases W.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w hw w' hw' hne => ?_⟩
    have : (w, w') ∈ W.offDiag := Finset.mem_offDiag.2 ⟨hw, hw', hne⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty _)
  · obtain ⟨z, hz, hmin⟩ := W.offDiag.exists_min_image (fun z => ‖z.1 - z.2‖) h
    refine ⟨‖z.1 - z.2‖, norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hz).2.2),
      fun w hw w' hw' hne => hmin (w, w') (Finset.mem_offDiag.2 ⟨hw, hw', hne⟩)⟩

end PlanarPacking
