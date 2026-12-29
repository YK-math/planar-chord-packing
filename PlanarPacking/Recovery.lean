module
public import PlanarPacking.OpenMain

/-!
# Limits for the recovery of the shape from the chord measure
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

theorem convexBody_edist_ne_top (A B : ConvexBody Plane) (a b : ℝ) (U V : Plane ≃ₗᵢ[ℝ] Plane) :
    Metric.hausdorffEDist (U '' (a • (A : Set Plane))) (V '' (b • (B : Set Plane))) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A.nonempty.smul_set.image _)
    (B.nonempty.smul_set.image _) ((A.isCompact.smul a).image U.continuous).isBounded
    ((B.isCompact.smul b).image V.continuous).isBounded

theorem shapeDist_nonneg (A B : Set Plane) : 0 ≤ shapeDist A B :=
  le_ciInf fun _ => Metric.hausdorffDist_nonneg

theorem shapeDist_le_hausdorff (A B : Set Plane) (U : Plane ≃ₗᵢ[ℝ] Plane) :
    shapeDist A B ≤ Metric.hausdorffDist ((outerRadius A)⁻¹ • A) (U '' ((outerRadius B)⁻¹ • B)) :=
  ciInf_le ⟨0, by rintro _ ⟨V, rfl⟩; exact Metric.hausdorffDist_nonneg⟩ U

theorem shapeDist_comm_le (A B : Set Plane) : shapeDist A B ≤ shapeDist B A := by
  refine le_ciInf fun U => (shapeDist_le_hausdorff A B U.symm).trans_eq ?_
  rw [← Metric.hausdorffDist_image U.isometry, Metric.hausdorffDist_comm, image_image]
  simp

theorem shapeDist_comm (A B : Set Plane) : shapeDist A B = shapeDist B A :=
  (shapeDist_comm_le A B).antisymm (shapeDist_comm_le B A)

theorem shapeDist_triangle (A B D : ConvexBody Plane) :
    shapeDist A D ≤ shapeDist A B + shapeDist B D := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U, hU⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (shapeDist A B) (half_pos hε))
  obtain ⟨V, hV⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (shapeDist B D) (half_pos hε))
  have h1 := shapeDist_le_hausdorff A D (V.trans U)
  have e := convexBody_edist_ne_top A B (outerRadius (A : Set Plane))⁻¹
    (outerRadius (B : Set Plane))⁻¹ (.refl ℝ _) U
  simp only [LinearIsometryEquiv.coe_refl, image_id] at e
  have h2 := Metric.hausdorffDist_triangle
    (u := (V.trans U) '' ((outerRadius (D : Set Plane))⁻¹ • (D : Set Plane))) e
  have h3 : Metric.hausdorffDist (U '' ((outerRadius (B : Set Plane))⁻¹ • (B : Set Plane)))
      ((V.trans U) '' ((outerRadius (D : Set Plane))⁻¹ • (D : Set Plane))) =
      Metric.hausdorffDist ((outerRadius (B : Set Plane))⁻¹ • (B : Set Plane))
        (V '' ((outerRadius (D : Set Plane))⁻¹ • (D : Set Plane))) := by
    rw [LinearIsometryEquiv.coe_trans, image_comp, Metric.hausdorffDist_image U.isometry]
  linarith

/-- An origin-symmetric convex body with interior points contains a disc around the origin. -/
theorem exists_between {K : ConvexBody Plane} (hs : ∀ x ∈ K, -x ∈ K)
    (hi : (interior (K : Set Plane)).Nonempty) : ∃ r R, Between r R (K : Set Plane) := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Plane)
  refine ⟨r / 4, R, by positivity, K.convex, K.isCompact.isClosed, fun y hy => ?_, hR⟩
  rw [mem_closedBall_zero_iff] at hy
  have h1 : x + (2 : ℝ) • y ∈ (K : Set Plane) := interior_subset (hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]; norm_num; linarith))
  have h2 : -x ∈ (K : Set Plane) := hs x (interior_subset hx)
  have h3 := K.convex h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  convert h3 using 1
  module

theorem Between.closedBall_innerRadius {r R : ℝ} {K : Set Plane} (B : Between r R K) :
    Metric.closedBall 0 (innerRadius K) ⊆ K := by
  have hpos : 0 < innerRadius K := B.pos.trans_le (le_innerRadius (fun y hy => B.norm_le hy) B.lower)
  rw [← closure_ball _ hpos.ne']
  refine closure_minimal (fun y hy => ?_) B.closed
  rw [mem_ball_zero_iff] at hy
  obtain ⟨s, hs, hys⟩ := exists_lt_of_lt_csSup ⟨r, B.lower⟩ hy
  exact hs (mem_closedBall_zero_iff.2 hys.le)

/-- The unit disc. -/
noncomputable def disc : ConvexBody Plane where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall _ _
  isCompact' := isCompact_closedBall _ _
  nonempty' := ⟨0, by simp⟩

theorem outerRadius_disc : outerRadius (disc : Set Plane) = 1 := by
  refine le_antisymm (outerRadius_le disc.nonempty fun y hy => mem_closedBall_zero_iff.1 hy) ?_
  have h : dir 0 ∈ (disc : Set Plane) := mem_closedBall_zero_iff.2 (norm_dir 0).le
  exact (norm_dir 0).ge.trans (norm_le_outerRadius (R := 1)
    (fun y hy => mem_closedBall_zero_iff.1 hy) h)

theorem Between.shapeDist_disc {r R : ℝ} {K : Set Plane} (B : Between r R K) :
    shapeDist K disc ≤ 1 - innerRadius K / outerRadius K := by
  have hp := B.outerRadius_pos
  have hr := le_innerRadius (fun y hy => B.norm_le hy) B.lower
  have hio : innerRadius K ≤ outerRadius K := by
    have h0 : 0 ≤ innerRadius K := B.pos.le.trans hr
    have h := norm_le_outerRadius (fun y hy => B.norm_le hy)
      (B.closedBall_innerRadius (by rw [mem_closedBall_zero_iff, norm_smul_dir h0] :
        innerRadius K • dir 0 ∈ _))
    rwa [norm_smul_dir h0] at h
  have hq : innerRadius K / outerRadius K ≤ 1 := (div_le_one hp).2 hio
  have hq0 : 0 ≤ innerRadius K / outerRadius K := div_nonneg (B.pos.le.trans hr) hp.le
  have h := shapeDist_le_hausdorff K disc (.refl ℝ _)
  rw [outerRadius_disc, inv_one, one_smul, LinearIsometryEquiv.coe_refl, image_id] at h
  obtain ⟨a1, a2⟩ := rescaled (δ := 1 - innerRadius K / outerRadius K) (fun y hy => B.norm_le hy)
    B.closedBall_innerRadius hp (by linarith)
  exact h.trans (hausdorffDist_le_of_between (by linarith) a1
    (fun y hy => mem_closedBall_zero_iff.1 hy) a2
    (Metric.closedBall_subset_closedBall (by linarith)) (by linarith))

namespace SeparatedSolutions
variable {p q c C : ℝ} {μ : Measure Plane} {L : ℕ} {K : Fin L → ConvexBody Plane}
  (S : SeparatedSolutions p q c C μ K)
include S

/-- Reporting the disc has error at most `C / q`. -/
theorem disc_error (i : Fin L) : shapeDist (K i) disc ≤ C / q := by
  obtain ⟨r, R, B⟩ := exists_between (S.symm i) (S.interior_nonempty i)
  linarith [B.shapeDist_disc, S.round i]

/-- A shape is close to at most one of the solutions. -/
theorem unique_near (hc : 0 < c / q) (T : ConvexBody Plane) {i j : Fin L}
    (hi : shapeDist (K i) T ≤ c / (3 * q)) (hj : shapeDist (K j) T ≤ c / (3 * q)) : i = j := by
  by_contra hij
  have h1 := S.separated i j hij
  have h2 := shapeDist_triangle (K i) T (K j)
  rw [shapeDist_comm T] at h2
  have e : c / (3 * q) = c / q / 3 := by rw [mul_comm, div_div]
  rw [e] at hi hj
  linarith

/-- **Recovery with a list of candidates.** The data `ω` (which may contain any number of samples
and the randomness of the procedure) have a law `obs` which depends on the body only through its
chord measure. If a procedure reports `r` candidates, then for one of the solutions a candidate is
within distance `c / (3 q)` with probability at most `r / L`. -/
theorem recovery {Ω : Type*} [MeasurableSpace Ω] (hc : 0 < c / q) (hL : 0 < L)
    (obs : Measure Plane → Measure Ω) [IsProbabilityMeasure (obs μ)] {r : ℕ}
    (est : Ω → Fin r → ConvexBody Plane)
    (hm : ∀ i, MeasurableSet {ω | ∃ j, shapeDist (K i) (est ω j) ≤ c / (3 * q)}) :
    ∃ i, obs (chordMeasure p q (K i)) {ω | ∃ j, shapeDist (K i) (est ω j) ≤ c / (3 * q)} ≤
      min 1 ((r : ℝ≥0∞) / (L : ℝ≥0∞)) := by
  classical
  set E : Fin L → Set Ω := fun i => {ω | ∃ j, shapeDist (K i) (est ω j) ≤ c / (3 * q)} with hE
  have h1 : ∑ i, obs μ (E i) ≤ r := by
    calc ∑ i, obs μ (E i) = ∑ i, ∫⁻ ω, (E i).indicator 1 ω ∂(obs μ) :=
          Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hm i)).symm
      _ = ∫⁻ ω, ∑ i, (E i).indicator 1 ω ∂(obs μ) :=
          (lintegral_finsetSum _ fun i _ => measurable_one.indicator (hm i)).symm
      _ ≤ ∫⁻ _, (r : ℝ≥0∞) ∂(obs μ) := by
          refine lintegral_mono fun ω => ?_
          have : ∑ i, (E i).indicator (1 : Ω → ℝ≥0∞) ω =
              ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ≥0∞) := by
            simp [indicator_apply, Finset.sum_ite]
          rw [this, Nat.cast_le]
          have hcard : (Finset.univ.filter fun i => ω ∈ E i).card ≤ Fintype.card (Fin r) := by
            rcases Nat.eq_zero_or_pos r with rfl | hr
            · simp [hE]
            haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
            choose! f hf using fun i (h : ω ∈ E i) => h
            refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
            intro i hi j hj hij
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi hj
            exact S.unique_near hc _ (hf i hi) (hij ▸ hf j hj)
          simpa using hcard
      _ = r := by simp
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => obs μ (E i)
  refine ⟨i, ?_⟩
  rw [S.solves i]
  refine le_min prob_le_one ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hL.ne')) (Or.inl (by simp)), mul_comm]
  refine le_trans ?_ h1
  calc (L : ℝ≥0∞) * obs μ (E i) = ∑ _j : Fin L, obs μ (E i) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => hi j

/-- **Error of a single estimate.** For one of the solutions the expected error of the procedure is
at least `(c / (3 q)) (1 - 1 / L)`. -/
theorem expected_error {Ω : Type*} [MeasurableSpace Ω] (hc : 0 < c / q) (hL : 0 < L)
    (obs : Measure Plane → Measure Ω) [IsProbabilityMeasure (obs μ)]
    (est : Ω → ConvexBody Plane) (hm : ∀ i, Measurable fun ω => shapeDist (K i) (est ω)) :
    ∃ i, ENNReal.ofReal (c / (3 * q) * (1 - 1 / L)) ≤
      ∫⁻ ω, ENNReal.ofReal (shapeDist (K i) (est ω)) ∂(obs (chordMeasure p q (K i))) := by
  have hm' : ∀ i, MeasurableSet {ω | shapeDist (K i) (est ω) ≤ c / (3 * q)} := fun i =>
    measurableSet_le (hm i) measurable_const
  obtain ⟨i, hi⟩ := S.recovery hc hL obs (r := 1) (fun ω _ => est ω) (by simpa using hm')
  refine ⟨i, ?_⟩
  rw [S.solves i] at hi ⊢
  simp only [exists_const, Nat.cast_one] at hi
  have h3 : 0 < c / (3 * q) := by
    have e : c / (3 * q) = c / q / 3 := by rw [mul_comm, div_div]
    rw [e]; positivity
  have h1 : ENNReal.ofReal (1 - 1 / L) ≤ obs μ {ω | shapeDist (K i) (est ω) ≤ c / (3 * q)}ᶜ := by
    rw [prob_compl_eq_one_sub (hm' i), ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hL), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    exact tsub_le_tsub_left (hi.trans (min_le_right _ _)) _
  rw [ENNReal.ofReal_mul h3.le]
  calc _ ≤ ENNReal.ofReal (c / (3 * q)) * obs μ {ω | shapeDist (K i) (est ω) ≤ c / (3 * q)}ᶜ := by
        gcongr
    _ = ∫⁻ ω in {ω | shapeDist (K i) (est ω) ≤ c / (3 * q)}ᶜ, ENNReal.ofReal (c / (3 * q)) ∂(obs μ) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in {ω | shapeDist (K i) (est ω) ≤ c / (3 * q)}ᶜ,
          ENNReal.ofReal (shapeDist (K i) (est ω)) ∂(obs μ) := by
        refine setLIntegral_mono' (hm' i).compl fun ω hω => ENNReal.ofReal_le_ofReal ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω
        exact hω.le
    _ ≤ _ := setLIntegral_le_lintegral _ _

end SeparatedSolutions
end PlanarPacking
