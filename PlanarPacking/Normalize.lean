module
public import PlanarPacking.Recovery

/-!
# The usual normalisation of the chord measures
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

theorem chord_set {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) {z : Plane} (hz : z ∈ K)
    (θ : ℝ) : 0 ≤ radialLength K z θ ∧
      {t : ℝ | 0 < t ∧ z + t • dir θ ∈ K} = Ioc 0 (radialLength K z θ) := by
  set T := {t : ℝ | 0 ≤ t ∧ z + t • dir θ ∈ K} with hT
  have h0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using hz⟩
  have hcl : IsClosed T := (isClosed_le continuous_const continuous_id).inter
    (hK.isClosed.preimage (by fun_prop : Continuous fun t : ℝ => z + t • dir θ))
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hb : BddAbove T := by
    refine ⟨2 * R, fun t ht => ?_⟩
    have h1 : ‖t • dir θ‖ = t := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg ht.1]
    have h2 := norm_sub_le (z + t • dir θ) z
    rw [add_sub_cancel_left, h1] at h2
    linarith [hR _ ht.2, hR _ hz]
  have hs : radialLength K z θ ∈ T := hcl.csSup_mem ⟨0, h0⟩ hb
  refine ⟨hs.1, Subset.antisymm (fun t ht => ⟨ht.1, le_csSup hb ⟨ht.1.le, ht.2⟩⟩) fun t ht => ?_⟩
  refine ⟨ht.1, ?_⟩
  have hpos := ht.1.trans_le ht.2
  have h3 := hc hz hs.2 (sub_nonneg.2 ((div_le_one hpos).2 ht.2)) (div_nonneg ht.1.le hpos.le)
    (by ring)
  convert h3 using 1
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hpos.ne']
  module

theorem lintegral_chord {q : ℝ} (hq : 1 < q) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Ioc 0 a, ENNReal.ofReal (r ^ (q - 2)) = ENNReal.ofReal (a ^ (q - 1) / (q - 1)) := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (q - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 hi)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => rpow_nonneg hr.1.le _),
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by linarith))]
  have e : q - 2 + 1 = q - 1 := by ring
  rw [e, zero_rpow (by linarith), sub_zero]

theorem potential_eq_dualVolume {q : ℝ} (hq : 1 < q) {K : Set Plane} (hK : IsCompact K)
    (hc : Convex ℝ K) {z : Plane} (hz : z ∈ K) :
    potential q K z = ENNReal.ofReal (2 / (q - 1)) * dualVolume q K z := by
  have hq1 : 0 < q - 1 := by linarith
  set f : Plane → ℝ≥0∞ := K.indicator fun y => ENNReal.ofReal (‖z - y‖ ^ (q - 3)) with hf
  have hfm : Measurable f := Measurable.indicator (by fun_prop) hK.isClosed.measurableSet
  have hgm : Measurable fun w : Plane => f (z + w) := hfm.comp (measurable_const_add z)
  have hprod : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal x.1 • f (z + toPl (polarCoord.symm x)) := by
    have : Measurable fun x : ℝ × ℝ => toPl (polarCoord.symm x) :=
      measurePreserving_toPl.measurable.comp (by
        have e : (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) =
          fun p => (p.1 * cos p.2, p.1 * sin p.2) := rfl
        rw [e]; fun_prop)
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hgm.comp this)
  have h1 : potential q K z = ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r • f (z + toPl (polarCoord.symm (r, θ))) := by
    rw [potential, ← lintegral_indicator hK.isClosed.measurableSet, ← hf,
      ← lintegral_add_left_eq_self _ z, ← measurePreserving_toPl.lintegral_comp hgm,
      ← lintegral_comp_polarCoord_symm, hprod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm' _ hm]
  have h2 : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • f (z + toPl (polarCoord.symm (r, θ)))
      = ENNReal.ofReal (1 / (q - 1)) * ENNReal.ofReal (radialLength K z θ ^ (q - 1)) := by
    intro θ
    obtain ⟨h0, hs⟩ := chord_set hK hc hz θ
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div, ← lintegral_chord hq h0, ← hs,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (by rw [hs]; exact measurableSet_Ioc)]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · have e : toPl (polarCoord.symm (r, θ)) = r • dir θ := by
        rw [polarCoord_symm_apply]; exact toPl_polar r θ
      rw [indicator_of_mem (mem_Ioi.2 hr), e, hf]
      by_cases hk : z + r • dir θ ∈ K
      · rw [indicator_of_mem hk, indicator_of_mem (show r ∈ {t : ℝ | 0 < t ∧ z + t • dir θ ∈ K} from ⟨hr, hk⟩), smul_eq_mul,
          ← ENNReal.ofReal_mul hr.le, sub_add_cancel_left, norm_neg, norm_smul_dir hr.le]
        congr 1
        nth_rewrite 1 [← rpow_one r]
        rw [← rpow_add hr]
        congr 1; ring
      · rw [indicator_of_notMem hk, indicator_of_notMem (show r ∉ {t : ℝ | 0 < t ∧ z + t • dir θ ∈ K} from fun h => hk h.2),
          smul_zero]
    · rw [indicator_of_notMem (by simpa using hr),
        indicator_of_notMem (show r ∉ {t : ℝ | 0 < t ∧ z + t • dir θ ∈ K} from fun h => hr h.1)]
  rw [h1]
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dualVolume, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), restrict_Ioo_eq_restrict_Ioc]
  congr 2
  field_simp

theorem Between.aemeasurable_gaussMap {r R : ℝ} {K : Set Plane} (B : Between r R K)
    {f : Plane → ℝ≥0∞} : AEMeasurable (gaussMap K) ((μH[1].restrict (frontier K)).withDensity f) := by
  refine AEMeasurable.mono_ac ?_ (withDensity_absolutelyContinuous _ _)
  refine ⟨nrm K, B.measurable_nrm, ?_⟩
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 B.corners_null)] with x hx hc
  have h : x ∈ frontier K \ corners K := ⟨hx, hc⟩
  rw [nrm, indicator_of_mem h]

/-- The measure `chordMeasure` differs from the usual chord measure by a constant factor. -/
theorem lpChordMeasure_eq (p : ℝ) {q : ℝ} (hq : 1 < q) {r R : ℝ} {K : Set Plane}
    (B : Between r R K) :
    lpChordMeasure p q K = ENNReal.ofReal (q * (q - 1) / (2 * π)) • chordMeasure p q K := by
  have hK := B.isCompact
  have hc := B.convex
  have hq1 : 0 < q - 1 := by linarith
  rw [lpChordMeasure, chordMeasure, ← Measure.map_smul _ B.aemeasurable_gaussMap,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine withDensity_congr_ae ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx => ?_)
  have h := potential_eq_dualVolume hq hK hc (hK.isClosed.frontier_subset hx)
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : ENNReal.ofReal (2 * q / π) =
      ENNReal.ofReal (q * (q - 1) / (2 * π)) * (2 * ENNReal.ofReal (2 / (q - 1))) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h, e]; ring

/-- The bodies of a separated family have the same chord measure in the usual normalisation. -/
theorem SeparatedSolutions.lpChordMeasure_eq {p q c C : ℝ} {μ : Measure Plane} {L : ℕ}
    {K : Fin L → ConvexBody Plane} (S : SeparatedSolutions p q c C μ K) (hq : 1 < q) (i : Fin L) :
    lpChordMeasure p q (K i) = ENNReal.ofReal (q * (q - 1) / (2 * π)) • μ := by
  obtain ⟨r, R, B⟩ := exists_between (S.symm i) (S.interior_nonempty i)
  rw [PlanarPacking.lpChordMeasure_eq p hq B, S.solves i]

end PlanarPacking
