module
public import PlanarPacking.Discrete

/-!
# Persistence of the solutions of a family of polygons for general even measures
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

theorem exists_mem_sphere : ∃ y : Plane, y ∈ sphere (0 : Plane) 1 :=
  (NormedSpace.sphere_nonempty.2 zero_le_one)

/-- Even measures on the circle are weak limits of even measures with finite support. -/
theorem exists_discrete_approx (μ : Measure Plane) [IsFiniteMeasure μ]
    (hμ : μ (sphere (0 : Plane) 1)ᶜ = 0) (hn : μ.map Neg.neg = μ) :
    ∃ (W : ℕ → Finset Plane) (ν : ℕ → Measure Plane), (∀ n, ∀ w ∈ W n, ‖w‖ = 1) ∧
      (∀ n, ∀ w ∈ W n, -w ∈ W n) ∧ (∀ n, IsFiniteMeasure (ν n)) ∧
      (∀ n, ν n (W n : Set Plane)ᶜ = 0) ∧ (∀ n, (ν n).map Neg.neg = ν n) ∧
      ∀ φ : Plane → ℝ, Continuous φ → (∀ y, |φ y| ≤ 1) →
        Tendsto (fun n => ∫ y, φ y ∂ν n) atTop (𝓝 (∫ y, φ y ∂μ)) := by
  classical
  obtain ⟨y₀, h₀⟩ := exists_mem_sphere
  set S : ℕ → SimpleFunc Plane Plane := fun n =>
    SimpleFunc.approxOn id measurable_id (sphere (0 : Plane) 1) y₀ h₀ n with hS
  have hSm : ∀ n x, S n x ∈ sphere (0 : Plane) 1 := fun n x =>
    SimpleFunc.approxOn_mem measurable_id h₀ n x
  have hSl : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 x) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx
    exact SimpleFunc.tendsto_approxOn measurable_id h₀ (subset_closure (not_notMem.1 hx))
  have hSn : ∀ n, Measurable fun x => -S n x := fun n => (S n).measurable.neg
  let ν : ℕ → Measure Plane := fun n =>
    (2⁻¹ : ℝ≥0) • (μ.map (S n) + μ.map fun x => -S n x)
  refine ⟨fun n => (S n).range ∪ (S n).range.image Neg.neg, ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n w hw
    rcases Finset.mem_union.1 hw with h | h
    · obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 h
      exact mem_sphere_zero_iff_norm.1 (hSm n x)
    · obtain ⟨w', h', rfl⟩ := Finset.mem_image.1 h
      obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 h'
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.1 (hSm n x)
  · intro n w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨w', h', rfl⟩ := Finset.mem_image.1 h
      rw [neg_neg]; exact Finset.mem_union_left _ h'
  · intro n
    haveI := Measure.isFiniteMeasure_map μ (S n)
    haveI := Measure.isFiniteMeasure_map μ (fun x => -S n x)
    infer_instance
  · intro n
    simp only [ν, Measure.smul_apply, Measure.add_apply]
    rw [Measure.map_apply (S n).measurable (Finset.measurableSet _).compl,
      Measure.map_apply (hSn n) (Finset.measurableSet _).compl]
    have h1 : (S n) ⁻¹' (((S n).range ∪ (S n).range.image Neg.neg : Finset Plane) : Set Plane)ᶜ
        = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, Finset.mem_coe, mem_empty_iff_false, iff_false,
        not_not]
      exact Finset.mem_union_left _ (SimpleFunc.mem_range_self _ x)
    have h2 : (fun x => -S n x) ⁻¹'
        (((S n).range ∪ (S n).range.image Neg.neg : Finset Plane) : Set Plane)ᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, Finset.mem_coe, mem_empty_iff_false, iff_false,
        not_not]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (SimpleFunc.mem_range_self _ x))
    rw [h1, h2]; simp
  · intro n
    simp only [ν]
    rw [Measure.map_smul, Measure.map_add _ _ measurable_neg,
      Measure.map_map measurable_neg (S n).measurable, Measure.map_map measurable_neg (hSn n),
      add_comm]
    congr 3
    · ext1 x; simp
    · exact measurable_neg.aemeasurable
  · intro φ hφ hb
    have i1 : ∀ g : ℕ → Plane → Plane, (∀ n, Measurable (g n)) → ∀ n,
        Integrable φ (μ.map (g n)) := by
      intro g hg n
      haveI := Measure.isFiniteMeasure_map μ (g n)
      exact Integrable.of_bound hφ.aestronglyMeasurable 1 (Eventually.of_forall hb)
    have h1 : ∀ n, ∫ y, φ y ∂ν n = 2⁻¹ * (∫ x, φ (S n x) ∂μ + ∫ x, φ (-S n x) ∂μ) := by
      intro n
      simp only [ν]
      rw [integral_smul_nnreal_measure, integral_add_measure
        (i1 (fun n => S n) (fun n => (S n).measurable) n) (i1 _ hSn n),
        integral_map (S n).measurable.aemeasurable hφ.aestronglyMeasurable,
        integral_map (hSn n).aemeasurable hφ.aestronglyMeasurable]
      rfl
    have h2 : Tendsto (fun n => ∫ x, φ (S n x) ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hφ.measurable.comp (S n).measurable).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun x => hb _)
        (hSl.mono fun x hx => (hφ.tendsto x).comp hx)
    have h3 : Tendsto (fun n => ∫ x, φ (-S n x) ∂μ) atTop (𝓝 (∫ x, φ (-x) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hφ.measurable.comp (hSn n)).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun x => hb _)
        (hSl.mono fun x hx => (hφ.tendsto (-x)).comp hx.neg)
    simp_rw [h1]
    have h4 := (h2.add h3).const_mul (2⁻¹ : ℝ)
    rw [integral_neg_of_even hn] at h4
    convert h4 using 2
    ring

open scoped Classical in
/-- **Persistence.** An even measure on the circle which is close to the measure with mass `M` at
every point of `U` is the chord measure of a symmetric body close to a polygon of the family. -/
theorem Family.persist {p q r R M ρ ε₀ : ℝ} {Z : Type*} [Fintype Z] {lo hi : Z → ℝ}
    {U : Finset Plane} {h : (Z → ℝ) → Plane → ℝ} {T : (Z → ℝ) → (Plane → ℝ) → Z → ℝ}
    (F : Family p q r R M ρ ε₀ lo hi U h T) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ ε > 0, ∀ μ : Measure Plane, IsFiniteMeasure μ → μ (sphere (0 : Plane) 1)ᶜ = 0 →
      μ.map Neg.neg = μ → (∀ u ∈ U, |∫ y, bump ρ u y ∂μ - M| < ε) → ∫ y, gap U y ∂μ < ε →
      ∃ x ∈ Icc lo hi, ∃ K, Between (r / 2) R K ∧ (∀ y ∈ K, -y ∈ K) ∧
        (1 - η) • polyF U (h x) ⊆ K ∧ K ⊆ polyF U (h x) ∧ chordMeasure p q K = μ := by
  have hr := F.r_pos
  have hR := F.R_pos
  have hrR : r ≤ R := (F.between lo (left_mem_Icc.2 F.hlo)).r_le_R
  have e0 : ∀ {c : ℝ}, 0 < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c := fun hc =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have e1 := (Finset.eventually_all U).2 fun u hu => F.masses_close hu (div_pos F.hε three_pos)
  obtain ⟨t, H1, t2, t3, t4, ht0⟩ := (e1.and ((e0 (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((e0 (div_pos (div_pos F.hε three_pos) hR)).and ((e0 hη).and
      eventually_mem_nhdsWithin)))).exists
  have ht0 : 0 < t := ht0
  set δ := t * r with hδd
  have hδt : δ / r = t := by rw [hδd]; field_simp
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ r / 2 := by rw [hδd]; nlinarith
  have hδ2 : δ / (2 * R) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨ε₁, H2, hε₁⟩ := ((F.body_close (by positivity : 0 < δ / (2 * R)) hδ2).and
    eventually_mem_nhdsWithin).exists
  have hε₁ : 0 < ε₁ := hε₁
  refine ⟨min (ε₀ / 3) ε₁, lt_min (div_pos F.hε three_pos) hε₁, ?_⟩
  intro μ _ hμ hneg h1 h2
  obtain ⟨W, ν, w1, w2, w3, w4, w5, w6⟩ := exists_discrete_approx μ hμ hneg
  have c1 : ∀ᶠ n in atTop, ∀ u ∈ U, |∫ y, bump ρ u y ∂ν n - M| < ε₀ / 3 := by
    refine (Finset.eventually_all U).2 fun u hu => ?_
    exact ((w6 _ (continuous_bump ρ u) (bump_abs F.hρ u)).sub_const M).abs.eventually
      (gt_mem_nhds ((h1 u hu).trans_le (min_le_left _ _)))
  have c2 : ∀ᶠ n in atTop, ∫ y, gap U y ∂ν n < ε₁ :=
    (w6 _ (continuous_gap U) (gap_abs U)).eventually (gt_mem_nhds (h2.trans_le (min_le_right _ _)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (c1.and c2)
  have sol : ∀ n, ∃ x ∈ Icc lo hi, ∃ K, Between (r / 2) R K ∧ (∀ y ∈ K, -y ∈ K) ∧
      (1 - t) • polyF U (h x) ⊆ K ∧ K ⊆ polyF U (h x) ∧ chordMeasure p q K = ν (n + N) := by
    intro n
    haveI := w3 (n + N)
    obtain ⟨d1, d2⟩ := hN (n + N) (by omega)
    have := F.discrete hδ hδr (by rw [hδt]; exact ((lt_div_iff₀ hR).1 t3).le)
      (by rw [hδt]; exact H1) H2 (V := W (n + N) \ U) (ν := ν (n + N))
      (fun v hv => w1 _ v (Finset.mem_sdiff.1 hv).1)
      (fun v hv => Finset.mem_sdiff.2 ⟨w2 _ v (Finset.mem_sdiff.1 hv).1, fun hc =>
        (Finset.mem_sdiff.1 hv).2 (by simpa using F.neg _ hc)⟩)
      Finset.disjoint_sdiff
      (measure_mono_null (compl_subset_compl.2 (by
        rw [Finset.union_sdiff_self_eq_union]; exact Finset.coe_subset.2 Finset.subset_union_right))
        (w4 (n + N)))
      (w5 _) (fun u hu => (d1 u hu).le) d2.le
    rwa [hδt] at this
  choose x hx K hK k1 k2 k3 k4 using sol
  obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨K₀, B₀, ψ, hψ, hc⟩ := exists_conv_subseq fun n => hK (φ n)
  have hcP := F.conv (fun n => hx (φ (ψ n))) hx₀ (hlim.comp hψ.tendsto_atTop)
  have BP := F.between x₀ hx₀
  have hcP2 : IsClosed (polyF U (h x₀)) := BP.closed
  haveI := B₀.isFiniteMeasure_chordMeasure p F.hq.le
  refine ⟨x₀, hx₀, K₀, B₀, ?_, ?_, ?_, ?_⟩
  · have h5 : (-1 : ℝ) • K₀ ⊆ K₀ := by
      refine conv_subset (conv_smul hc (-1)) hc (fun n => ?_) B₀.closed
      rintro _ ⟨y, hy, rfl⟩
      simpa using k1 _ y hy
    intro y hy
    simpa using h5 (smul_mem_smul_set hy)
  · have hcP3 := conv_subset (conv_smul hcP (1 - t)) hc (fun n => k2 _) B₀.closed
    exact (BP.smul_mono (by linarith) (by linarith)).trans hcP3
  · exact conv_subset hc hcP (fun n => k3 _) hcP2
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have l1 := tendsto_integral_chordMeasure (fun n => hK (φ (ψ n))) B₀ hc p F.hq
      f.continuous f.norm_coe_le_norm
    simp_rw [k4] at l1
    refine tendsto_nhds_unique l1 ?_
    have hf0 : 0 < ‖f‖ + 1 := by positivity
    have l2 := (w6 (fun y => (‖f‖ + 1)⁻¹ * f y) (by fun_prop) fun y => by
      rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hf0]
      have := f.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at this
      linarith).const_mul (‖f‖ + 1)
    simp only [integral_const_mul, mul_inv_cancel_left₀ hf0.ne'] at l2
    exact l2.comp ((tendsto_add_atTop_nat N).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))

end PlanarPacking
