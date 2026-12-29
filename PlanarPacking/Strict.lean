module
public import PlanarPacking.Normalize

/-!
# Solutions for a continuous positive density: unique support points
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

theorem continuous_dir : Continuous dir := by unfold dir; fun_prop

theorem dir_eq_iff {s t : ℝ} (h : dir s = dir t) : ∃ n : ℤ, (n : ℝ) * (2 * π) = s - t := by
  have h0 : cos s = cos t := by simpa [dir] using congrFun (congrArg (fun v : Plane => v.ofLp) h) 0
  have h1 : sin s = sin t := by simpa [dir] using congrFun (congrArg (fun v : Plane => v.ofLp) h) 1
  refine (cos_eq_one_iff _).1 ?_
  rw [cos_sub, h0, h1]; linarith [sin_sq_add_cos_sq t]

theorem dir_periodic : Function.Periodic dir (2 * π) := fun t => by simp [dir]

theorem dir_inj_of_lt {s t : ℝ} (h : dir s = dir t) (h1 : |s - t| < 2 * π) : s = t := by
  obtain ⟨n, hn⟩ := dir_eq_iff h
  have hp := pi_pos
  have h2 : |(n : ℝ)| < 1 := by
    rw [← hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
    exact lt_of_mul_lt_mul_right (by linarith) (by positivity : 0 ≤ 2 * π)
  have h3 : n = 0 := by
    rw [abs_lt] at h2
    have a1 : (-1 : ℤ) < n := by exact_mod_cast h2.1
    have a2 : n < 1 := by exact_mod_cast h2.2
    omega
  rw [h3] at hn; push_cast at hn; linarith

theorem measurableSet_arc (a b : ℝ) : MeasurableSet (dir '' Icc a b) :=
  (isCompact_Icc.image continuous_dir).measurableSet

theorem circleMeasure_arc {g : ℝ → ℝ} (hg : Measurable g) (hper : Function.Periodic g (2 * π))
    {a b : ℝ} (hab : a ≤ b) (hb : b < a + 2 * π) :
    circleMeasure g (dir '' Icc a b) = ∫⁻ θ in Icc a b, ENNReal.ofReal (g θ) := by
  have hA := measurableSet_arc a b
  have hA' : MeasurableSet (dir ⁻¹' (dir '' Icc a b)) := continuous_dir.measurable hA
  set F : ℝ → ℝ≥0∞ := (dir ⁻¹' (dir '' Icc a b)).indicator fun θ => ENNReal.ofReal (g θ) with hF
  have hFp : Function.Periodic F (2 * π) := fun θ => by
    have h1 : dir (θ + 2 * π) = dir θ := dir_periodic θ
    have h2 : g (θ + 2 * π) = g θ := hper θ
    have h3 : (θ + 2 * π ∈ dir ⁻¹' (dir '' Icc a b)) = (θ ∈ dir ⁻¹' (dir '' Icc a b)) := by
      rw [mem_preimage, mem_preimage, h1]
    by_cases h : θ ∈ dir ⁻¹' (dir '' Icc a b)
    · rw [hF, indicator_of_mem h, indicator_of_mem (h3.mpr h), h2]
    · rw [hF, indicator_of_notMem h, indicator_of_notMem (fun h' => h (h3.mp h'))]
  rw [circleMeasure, map_apply continuous_dir.measurable hA, withDensity_apply _ hA',
    ← lintegral_indicator hA', ← hF]
  set c := (a + b - 2 * π) / 2 with hc
  have hp := two_pi_pos
  have h1 : ∫⁻ θ in Ioc 0 (2 * π), F θ = ∫⁻ θ in Ioc c (c + 2 * π), F θ := by
    have e := (isAddFundamentalDomain_Ioc hp 0).setLIntegral_eq (isAddFundamentalDomain_Ioc hp c) F
      hFp.map_vadd_zmultiples
    rwa [zero_add] at e
  rw [h1, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun θ => ?_
  by_cases h : θ ∈ Icc a b
  · have h2 : θ ∈ Ioc c (c + 2 * π) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_mem h2, hF, indicator_of_mem (mem_preimage.2 (mem_image_of_mem _ h)),
      indicator_of_mem h]
  · rw [indicator_of_notMem h]
    by_cases h2 : θ ∈ Ioc c (c + 2 * π)
    · rw [indicator_of_mem h2, hF, indicator_of_notMem]
      rintro ⟨t, ht, hte⟩
      have : t = θ := dir_inj_of_lt hte (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, h2.1, h2.2])
      exact h (this ▸ ht)
    · rw [indicator_of_notMem h2]

theorem eq_fr (θ : ℝ) (x : Plane) : x = fr θ (⟪x, dir θ⟫, ⟪x, dir (θ + π / 2)⟫) := by
  rw [fr_eq]
  have h := sin_sq_add_cos_sq θ
  ext i
  fin_cases i <;>
    simp [dir, cos_add_pi_div_two, sin_add_pi_div_two, PiLp.inner_apply, Fin.sum_univ_two]
  · linear_combination -(x 0) * h
  · linear_combination -(x 1) * h

theorem inner_fr_dir (θ : ℝ) (z : ℝ × ℝ) : ⟪fr θ z, dir θ⟫ = z.1 := by
  have : dir θ = fr θ (1, 0) := by rw [fr_eq]; simp
  rw [this, inner_fr]; simp

theorem smul_fr (θ s : ℝ) (z : ℝ × ℝ) : s • fr θ z = fr θ (s * z.1, s * z.2) := by
  rw [fr_eq, fr_eq, smul_add, smul_smul, smul_smul]

/-- A body whose chord measure has a continuous positive density on the circle. -/
structure CircleSolution (p q : ℝ) (g : ℝ → ℝ) (r R : ℝ) (K : Set Plane) : Prop where
  between : Between r R K
  hq : 3 < q
  sol : chordMeasure p q K = circleMeasure g
  cont : Continuous g
  pos : ∀ θ, 0 < g θ
  per : Function.Periodic g (2 * π)

/-- The part of `K` below the boundary points with outer normal in an arc. -/
def sector (K : Set Plane) (a b : ℝ) : Set Plane :=
  K ∩ {y | nrm K (rad K y) ∈ dir '' Icc a b}

namespace CircleSolution
variable {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane} (S : CircleSolution p q g r R K)
include S

theorem measurableSet_sector (a b : ℝ) : MeasurableSet (sector K a b) :=
  S.between.closed.measurableSet.inter
    ((S.between.measurable_nrm.comp S.between.measurable_rad) (measurableSet_arc a b))

theorem lintegral_sector {a b : ℝ} (hab : a ≤ b) (hb : b < a + 2 * π) :
    ∫⁻ y in sector K a b, ENNReal.ofReal (dens p q K y) =
      ∫⁻ θ in Icc a b, ENNReal.ofReal (g θ) := by
  have hA := measurableSet_arc a b
  rw [← circleMeasure_arc S.cont.measurable S.per hab hb, ← S.sol, ← lintegral_indicator_one hA,
    S.between.lintegral_chordMeasure p S.hq.le (measurable_one.indicator hA),
    ← lintegral_indicator (S.measurableSet_sector a b),
    ← lintegral_indicator S.between.closed.measurableSet]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ K
  · by_cases h : nrm K (rad K y) ∈ dir '' Icc a b
    · rw [indicator_of_mem (show y ∈ sector K a b from ⟨hy, h⟩), indicator_of_mem hy,
        indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (show y ∉ sector K a b from fun h' => h h'.2), indicator_of_mem hy,
        indicator_of_notMem h, zero_mul]
  · rw [indicator_of_notMem (show y ∉ sector K a b from fun h' => hy h'.1), indicator_of_notMem hy]

/-- There is only one support point in each direction. -/
theorem unique_support {x y : Plane} {θ : ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (hxn : IsOuterNormal K x (dir θ)) (hyn : IsOuterNormal K y (dir θ)) : x = y := by
  have B := S.between
  set c := supp K (dir θ) with hc
  have hc0 : 0 < c := B.pos.trans_le (B.r_le_supp (norm_dir θ))
  have hxe := eq_fr θ x
  have hye := eq_fr θ y
  rw [← B.supp_eq hx hxn, ← hc] at hxe
  rw [← B.supp_eq hy hyn, ← hc] at hye
  set s := ⟪x, dir (θ + π / 2)⟫
  set s' := ⟪y, dir (θ + π / 2)⟫
  by_contra hne
  have hss : s ≠ s' := fun h => hne (by rw [hxe, hye, h])
  -- the cone over the segment
  set M := (fun z : ℝ × ℝ => fr θ (z.2 * c, z.2 * z.1)) '' (uIcc s s' ×ˢ Ioc 0 1) with hM
  have hvol : volume M ≠ 0 := by
    rw [hM, volume_model measurableSet_uIcc hc0, Real.volume_interval]
    refine mul_ne_zero ?_ ?_ <;> rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    · positivity
    · exact abs_pos.2 (sub_ne_zero.2 hss.symm)
  have hsub : ∀ᵐ z, z ∈ M → z ∈ sector K θ θ := by
    filter_upwards [B.ae_smooth] with z hz hzM
    obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩ := hzM
    simp only at hv ht hz ⊢
    have e : fr θ (t * c, t * v) = t • fr θ (c, v) := (smul_fr θ t (c, v)).symm
    have hmem : fr θ (c, v) ∈ K := by
      rw [← segment_eq_uIcc] at hv
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
      have h1 := B.convex hx hy ha hb hab
      convert h1 using 1
      rw [hxe, hye]
      rw [smul_fr, smul_fr, fr_eq, fr_eq, fr_eq]
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [smul_eq_mul]
      module
    have hn : IsOuterNormal K (fr θ (c, v)) (dir θ) :=
      ⟨norm_dir θ, fun w hw => by rw [inner_fr_dir]; exact B.le_supp hw _⟩
    have hfr := Between.mem_frontier_of_normal hmem hn
    rw [e] at hz ⊢
    obtain ⟨hg, hr⟩ := B.rad_smul hfr ht.1
    refine ⟨B.gauge_le_one_iff.1 (hg.le.trans ht.2), ?_⟩
    rw [hr] at hz
    refine ⟨θ, ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [hr, nrm, indicator_of_mem hz.2]
    refine (Between.gaussMap_eq ?_ hn).symm
    by_contra h
    exact hz.2.2 ⟨hfr, h⟩
  have h0 := S.lintegral_sector (le_refl θ) (by linarith [pi_pos])
  rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure,
    lintegral_eq_zero_iff (B.measurable_dens p S.hq.le).ennreal_ofReal] at h0
  have h1 := (ae_restrict_iff' (S.measurableSet_sector θ θ)).1 h0
  refine hvol (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h1, hsub, B.ae_smooth] with z a1 a2 a3 hzM
  have a4 := a1 (a2 hzM)
  rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at a4
  exact a4.not_gt (B.dens_pos p S.hq.le a3.2)

end CircleSolution

/-- A support point in the direction `dir θ`. -/
noncomputable def pt (K : Set Plane) (θ : ℝ) : Plane :=
  open scoped Classical in
  if h : ∃ x ∈ K, IsOuterNormal K x (dir θ) then h.choose else 0

namespace CircleSolution
variable {p q : ℝ} {g : ℝ → ℝ} {r R : ℝ} {K : Set Plane} (S : CircleSolution p q g r R K)
include S

theorem pt_spec (θ : ℝ) : pt K θ ∈ K ∧ IsOuterNormal K (pt K θ) (dir θ) := by
  have h : ∃ x ∈ K, IsOuterNormal K x (dir θ) := by
    obtain ⟨x, hx, h⟩ := S.between.exists_supp (dir θ)
    exact ⟨x, hx, norm_dir θ, fun y hy => by rw [h]; exact S.between.le_supp hy _⟩
  rw [pt, dif_pos h]; exact h.choose_spec

theorem eq_pt {x : Plane} {θ : ℝ} (hx : x ∈ K) (h : IsOuterNormal K x (dir θ)) : x = pt K θ :=
  S.unique_support hx (S.pt_spec θ).1 h (S.pt_spec θ).2

theorem inner_pt (θ : ℝ) : ⟪pt K θ, dir θ⟫ = supp K (dir θ) :=
  (S.between.supp_eq (S.pt_spec θ).1 (S.pt_spec θ).2).symm

theorem pt_mem_frontier (θ : ℝ) : pt K θ ∈ frontier K :=
  Between.mem_frontier_of_normal (S.pt_spec θ).1 (S.pt_spec θ).2

theorem pt_periodic : Function.Periodic (pt K) (2 * π) := fun θ =>
  S.eq_pt (S.pt_spec _).1 (by have := (S.pt_spec (θ + 2 * π)).2; rwa [dir_periodic θ] at this)

theorem continuous_pt : Continuous (pt K) := by
  rw [continuous_iff_seqContinuous]
  intro t t₀ ht
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨x, hx, φ, hφ, hlim⟩ := S.between.isCompact.tendsto_subseq
    (x := fun n => pt K (t (ns n))) fun n => (S.pt_spec _).1
  refine ⟨φ, ?_⟩
  have h1 : Tendsto (fun n => dir (t (ns (φ n)))) atTop (𝓝 (dir t₀)) :=
    (continuous_dir.tendsto t₀).comp (ht.comp (hns.comp hφ.tendsto_atTop))
  have h2 : x = pt K t₀ := S.eq_pt hx ⟨norm_dir _, fun y hy =>
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner h1) (hlim.inner h1) fun n =>
      (S.pt_spec _).2.2 y hy⟩
  exact h2 ▸ hlim

end CircleSolution
end PlanarPacking
