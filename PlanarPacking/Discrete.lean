module
public import PlanarPacking.Family

/-!
# Solving the equation for a measure with finite support near the equal-mass measure
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

theorem atom_neg {μ : Measure Plane} (h : μ.map Neg.neg = μ) (w : Plane) :
    μ.real {-w} = μ.real {w} := by
  rw [measureReal_def, measureReal_def]
  congr 1
  conv_lhs => rw [← h]
  rw [Measure.map_apply measurable_neg (measurableSet_singleton _)]
  congr 1; ext y; simp

theorem integral_neg_of_even {μ : Measure Plane} (h : μ.map Neg.neg = μ) (f : Plane → ℝ) :
    ∫ y, f (-y) ∂μ = ∫ y, f y ∂μ := by
  conv_rhs => rw [← h]
  exact ((Homeomorph.neg Plane).measurableEmbedding.integral_map f).symm

open scoped Classical in
theorem Family.discrete {p q r R M ρ ε₀ : ℝ} {Z : Type*} [Fintype Z] {lo hi : Z → ℝ}
    {U : Finset Plane} {h : (Z → ℝ) → Plane → ℝ} {T : (Z → ℝ) → (Plane → ℝ) → Z → ℝ}
    (F : Family p q r R M ρ ε₀ lo hi U h T) {δ ε₁ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r / 2)
    (hδR : δ / r * R ≤ ε₀ / 3)
    (H1 : ∀ u ∈ U, ∀ x ∈ Icc lo hi, ∀ K, Between (r / 2) R K →
      (1 - δ / r) • polyF U (h x) ⊆ K → K ⊆ polyF U (h x) →
      |∫ y, bump ρ u y ∂chordMeasure p q K - (chordMeasure p q (polyF U (h x))).real {u}| ≤ ε₀ / 3)
    (H2 : ∀ x ∈ Icc lo hi, ∀ K, Between (r / 2) R K → (∀ u ∈ U, supp K u = h x u) →
      ∫ y, gap U y ∂chordMeasure p q K ≤ ε₁ → (1 - δ / (2 * R)) • polyF U (h x) ⊆ K)
    {V : Finset Plane} (hV : ∀ v ∈ V, ‖v‖ = 1) (hVn : ∀ v ∈ V, -v ∈ V) (hUV : Disjoint U V)
    {ν : Measure Plane} [IsFiniteMeasure ν] (hν : ν ((U ∪ V : Finset Plane) : Set Plane)ᶜ = 0)
    (hνn : ν.map Neg.neg = ν) (hν1 : ∀ u ∈ U, |∫ y, bump ρ u y ∂ν - M| ≤ ε₀ / 3)
    (hν2 : ∫ y, gap U y ∂ν ≤ ε₁) :
    ∃ x ∈ Icc lo hi, ∃ K, Between (r / 2) R K ∧ (∀ y ∈ K, -y ∈ K) ∧
      (1 - δ / r) • polyF U (h x) ⊆ K ∧ K ⊆ polyF U (h x) ∧ chordMeasure p q K = ν := by
  have hr := F.r_pos
  have hR := F.R_pos
  obtain ⟨σ, hσ, hsep⟩ := exists_sep (U ∪ V)
  -- the extension of the cutting parameters by zero
  let ext : (Z ⊕ V → ℝ) → Plane → ℝ := fun z w => if hw : w ∈ V then z (Sum.inr ⟨w, hw⟩) else 0
  let lo' : Z ⊕ V → ℝ := Sum.elim lo 0
  let hi' : Z ⊕ V → ℝ := Sum.elim hi 1
  let X : (Z ⊕ V → ℝ) → Z → ℝ := fun z i => z (Sum.inl i)
  have hX : ∀ z ∈ Icc lo' hi', X z ∈ Icc lo hi := fun z hz =>
    ⟨fun i => hz.1 (Sum.inl i), fun i => hz.2 (Sum.inl i)⟩
  have hext1 : ∀ z ∈ Icc lo' hi', ∀ w, ext z w ≤ 1 := by
    intro z hz w
    simp only [ext]
    split_ifs with hw
    · exact hz.2 (Sum.inr ⟨w, hw⟩)
    · exact zero_le_one
  have hext0 : ∀ z ∈ Icc lo' hi', ∀ w, 0 ≤ ext z w := by
    intro z hz w
    simp only [ext]
    split_ifs with hw
    · exact hz.1 (Sum.inr ⟨w, hw⟩)
    · exact le_rfl
  let K : (Z ⊕ V → ℝ) → Set Plane := fun z => polyF (U ∪ V) (cutH U h δ (X z) (ext z))
  have hK : ∀ z ∈ Icc lo' hi', (∀ w ∈ U ∪ V, 0 < cutH U h δ (X z) (ext z) w) ∧
      (1 - δ / r) • polyF U (h (X z)) ⊆ K z ∧ K z ⊆ polyF U (h (X z)) ∧ Between (r / 2) R (K z) :=
    fun z hz => F.cut_between hV hδ hδr (hX z hz) (hext1 z hz)
  let Y : (Z ⊕ V → ℝ) → Plane → ℝ := fun z u =>
    ∫ y, bump ρ u y ∂chordMeasure p q (K z) - ∫ y, bump ρ u y ∂ν + M +
      (supp (K z) u - h (X z) u)
  let f : (Z ⊕ V → ℝ) → Z ⊕ V → ℝ := fun z => Sum.elim (T (X z) (Y z)) fun v =>
    max 0 (min 1 (ext z v - (∫ y, bump σ v y ∂chordMeasure p q (K z) - ν.real {(v : Plane)})))
  have hnorm : ∀ w ∈ U ∪ V, ‖w‖ = 1 := fun w hw =>
    (Finset.mem_union.1 hw).elim (F.norm w) (hV w)
  have hfin : ∀ z ∈ Icc lo' hi', IsFiniteMeasure (chordMeasure p q (K z)) := fun z hz =>
    (hK z hz).2.2.2.isFiniteMeasure_chordMeasure p F.hq.le
  have hat : ∀ z ∈ Icc lo' hi', chordMeasure p q (K z) ((U ∪ V : Finset Plane) : Set Plane)ᶜ = 0 :=
    fun z hz => (polyF_atom p q hnorm (hK z hz).1).1
  have hbox : lo' ≤ hi' := by
    rintro (i | v)
    · exact F.hlo i
    · exact zero_le_one
  -- continuity
  have hf : ContinuousOn f (Icc lo' hi') := by
    intro z₀ hz₀
    refine tendsto_of_seq_tendsto fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := tendsto_nhdsWithin_iff.1 hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 hz2
    rw [← tendsto_add_atTop_iff_nat N]
    set a : ℕ → Z ⊕ V → ℝ := fun n => z (n + N) with ha
    have ham : ∀ n, a n ∈ Icc lo' hi' := fun n => hN _ (by omega)
    have hal : Tendsto a atTop (𝓝 z₀) := (tendsto_add_atTop_iff_nat N).2 hz1
    have hXl : Tendsto (fun n => X (a n)) atTop (𝓝 (X z₀)) :=
      tendsto_pi_nhds.2 fun i => (tendsto_pi_nhds.1 hal) (Sum.inl i)
    have hel : ∀ w, Tendsto (fun n => ext (a n) w) atTop (𝓝 (ext z₀ w)) := by
      intro w
      simp only [ext]
      split_ifs with hw
      · exact (tendsto_pi_nhds.1 hal) _
      · exact tendsto_const_nhds
    have hc : Conv (fun n => K (a n)) (K z₀) := conv_polyF (hK z₀ hz₀).1 fun w _ =>
      F.cutH_tendsto (fun n => hX _ (ham n)) (hX _ hz₀) hXl hel w
    have hB := fun n => (hK _ (ham n)).2.2.2
    have hB0 := (hK z₀ hz₀).2.2.2
    refine tendsto_pi_nhds.2 ?_
    rintro (i | v)
    · refine (tendsto_pi_nhds.1 (F.contT (fun n => X (a n)) (fun n => Y (a n)) (X z₀) (Y z₀) hXl ?_)) i
      intro u hu
      exact (((tendsto_integral_chordMeasure hB hB0 hc p F.hq (continuous_bump ρ u)
        (bump_abs F.hρ u)).sub_const _).add_const _).add ((supp_tendsto hB hB0 hc u).sub
        (F.h_tendsto (fun n => hX _ (ham n)) (hX _ hz₀) hXl hu))
    · exact tendsto_const_nhds.max (tendsto_const_nhds.min ((hel v).sub
        ((tendsto_integral_chordMeasure hB hB0 hc p F.hq (continuous_bump σ v)
          (bump_abs hσ v)).sub_const _)))
  -- the box is mapped to itself
  have hself : ∀ z ∈ Icc lo' hi', f z ∈ Icc lo' hi' := by
    intro z hz
    obtain ⟨k1, k2, k3, k4⟩ := hK z hz
    have hx := hX z hz
    have B := F.between _ hx
    have key : T (X z) (Y z) ∈ Icc lo hi := by
      refine F.self _ hx _ fun u hu => ?_
      have e1 := H1 u hu _ hx _ k4 k2 k3
      have e2 := hν1 u hu
      have e3 : supp (K z) u ≤ h (X z) u := by
        rw [← F.attained _ hx u hu]
        exact k4.supp_le fun y hy => B.le_supp (k3 hy) u
      have hc0 : 0 ≤ 1 - δ / r := by
        have : δ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
        linarith
      have e4 := B.supp_smul_le k4 hc0 k2 u
      rw [F.attained _ hx u hu] at e4
      have e5 : δ / r * h (X z) u ≤ δ / r * R := by
        gcongr
        rw [← F.attained _ hx u hu]; exact B.supp_le_R (F.norm u hu)
      rw [abs_le] at e1 e2 ⊢
      constructor <;> simp only [Y] <;> linarith [e1.1, e1.2, e2.1, e2.2]
    constructor
    · rintro (i | v)
      · exact key.1 i
      · exact le_max_left _ _
    · rintro (i | v)
      · exact key.2 i
      · exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨z, hz, hfz⟩ := brouwer_box hbox hf hself
  obtain ⟨k1, k2, k3, k4⟩ := hK z hz
  have hx := hX z hz
  have B := F.between _ hx
  haveI := hfin z hz
  have hsym : ∀ y ∈ K z, -y ∈ K z := F.cut_sym hVn hx
  have hneg := k4.chordMeasure_neg hsym p F.hq.le
  set μ := chordMeasure p q (K z) with hμ
  have hTx : T (X z) (Y z) = X z := by
    funext i; exact congrFun hfz (Sum.inl i)
  -- the cutting parameters
  have hclamp : ∀ v ∈ V, ext z v = max 0 (min 1 (ext z v - (μ.real {v} - ν.real {v}))) := by
    intro v hv
    have h1 := congrFun hfz (Sum.inr ⟨v, hv⟩)
    simp only [f, Sum.elim_inr] at h1
    rw [atom_eq hσ hsep (hat z hz) (Finset.mem_union_right _ hv)] at h1
    rw [h1]
    simp [ext, hv]
  have hpos_le : ∀ v ∈ V, 0 < ext z v → μ.real {v} ≤ ν.real {v} := by
    intro v hv h0
    by_contra hcon
    push Not at hcon
    have h1 := hclamp v hv
    have h2 : max 0 (min 1 (ext z v - (μ.real {v} - ν.real {v}))) < ext z v :=
      max_lt h0 ((min_le_right _ _).trans_lt (by linarith))
    linarith
  have hlt_ge : ∀ v ∈ V, ext z v < 1 → ν.real {v} ≤ μ.real {v} := by
    intro v hv h0
    by_contra hcon
    push Not at hcon
    have h1 := hclamp v hv
    have h2 : ext z v < max 0 (min 1 (ext z v - (μ.real {v} - ν.real {v}))) :=
      lt_max_of_lt_right (lt_min h0 (by linarith))
    linarith
  have hle : ∀ v ∈ V, μ.real {v} ≤ ν.real {v} := by
    intro v hv
    have hvU : v ∉ U := fun h => Finset.disjoint_left.1 hUV h hv
    rcases (hext0 z hz v).eq_or_lt with h0 | h0
    · rcases (hext0 z hz (-v)).eq_or_lt with h1 | h1
      · have h2 : μ {v} = 0 := by
          refine (polyF_atom p q hnorm k1).2 v (Finset.mem_union_right _ hv) fun y hy => ?_
          have h3 := B.le_supp (k3 hy) v
          simp only [cutH, if_neg hvU, ← h0, ← h1, F.suppP_neg hx]
          refine lt_min ?_ ?_ <;> linarith
        rw [measureReal_def, h2]; simp
      · have := hpos_le _ (hVn v hv) h1
        rwa [atom_neg hneg, atom_neg hνn] at this
    · exact hpos_le v hv h0
  -- integrals against the two measures
  have hint : ∀ g : Plane → ℝ, ∫ y, g y ∂μ = ∑ u ∈ U, μ.real {u} * g u + ∑ v ∈ V, μ.real {v} * g v :=
    fun g => by rw [integral_of_support (hat z hz), Finset.sum_union hUV]
  have hint' : ∀ g : Plane → ℝ, ∫ y, g y ∂ν = ∑ u ∈ U, ν.real {u} * g u + ∑ v ∈ V, ν.real {v} * g v :=
    fun g => by rw [integral_of_support hν, Finset.sum_union hUV]
  have hbU : ∀ (m : Measure Plane) (u : Plane), u ∈ U →
      ∑ u' ∈ U, m.real {u'} * bump ρ u u' = m.real {u} := by
    intro m u hu
    rw [Finset.sum_eq_single u]
    · rw [bump_self, mul_one]
    · intro v hv hvu; rw [bump_far F.hρ (F.sep v hv u hu hvu), mul_zero]
    · intro h; exact absurd hu h
  have hYM : ∀ u ∈ U, Y z u = M := by
    refine F.fixed _ hx _ (fun u hu => ?_) hTx
    have e1 : ∀ (m : Measure Plane), m.map Neg.neg = m →
        ∫ y, bump ρ (-u) y ∂m = ∫ y, bump ρ u y ∂m := by
      intro m hm
      rw [← integral_neg_of_even hm]
      simp only [bump_neg]
    simp only [Y]
    rw [e1 _ hneg, e1 _ hνn, k4.supp_neg hsym, F.even _ hx u hu]
  have hsupp : ∀ u ∈ U, supp (K z) u = h (X z) u := by
    intro u hu
    have hle' : supp (K z) u ≤ h (X z) u := by
      rw [← F.attained _ hx u hu]
      exact k4.supp_le fun y hy => B.le_supp (k3 hy) u
    refine hle'.eq_of_not_lt fun hlt => ?_
    have h2 : μ {u} = 0 := by
      refine (polyF_atom p q hnorm k1).2 u (Finset.mem_union_left _ hu) fun y hy => ?_
      rw [cutH_mem hu]
      exact (k4.le_supp hy u).trans_lt hlt
    have h3 := hYM u hu
    simp only [Y] at h3
    rw [hint, hint', hbU _ u hu, hbU _ u hu, measureReal_def, h2] at h3
    have h4 : ∑ v ∈ V, μ.real {v} * bump ρ u v ≤ ∑ v ∈ V, ν.real {v} * bump ρ u v :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hle v hv) (bump_nonneg _ _ _)
    have h5 : 0 ≤ ν.real {u} := measureReal_nonneg
    simp only [ENNReal.toReal_zero] at h3
    linarith
  have hgap : ∫ y, gap U y ∂μ ≤ ε₁ := by
    refine le_trans ?_ hν2
    rw [hint, hint']
    have h0 : ∀ m : Measure Plane, ∑ u ∈ U, m.real {u} * gap U u = 0 := fun m =>
      Finset.sum_eq_zero fun u hu => by rw [(gap_eq_zero F.nonempty).2 hu, mul_zero]
    rw [h0, h0]
    gcongr with v hv
    · exact gap_nonneg _ _
    · exact hle v hv
  have hclose := H2 _ hx _ k4 hsupp hgap
  have hlt1 : ∀ v ∈ V, ext z v < 1 := by
    intro v hv
    refine lt_of_le_of_ne (hext1 z hz v) fun h1 => ?_
    have hvU : v ∉ U := fun h => Finset.disjoint_left.1 hUV h hv
    have h2 : supp (K z) v ≤ supp (polyF U (h (X z))) v - δ := by
      refine k4.supp_le fun y hy => ?_
      have := hy v (Finset.mem_union_right _ hv)
      simp only [cutH, if_neg hvU, h1] at this
      have := this.trans (min_le_left _ _)
      linarith
    have hd : δ / (2 * R) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : r ≤ R := B.r_le_R
      linarith
    have h3 := B.supp_smul_le k4 (by linarith : 0 ≤ 1 - δ / (2 * R)) hclose v
    have h4 : δ / (2 * R) * supp (polyF U (h (X z))) v ≤ δ / (2 * R) * R := by
      gcongr; exact B.supp_le_R (hV v hv)
    have h5 : δ / (2 * R) * R = δ / 2 := by field_simp
    linarith
  have hVeq : ∀ v ∈ V, μ.real {v} = ν.real {v} := fun v hv =>
    le_antisymm (hle v hv) (hlt_ge v hv (hlt1 v hv))
  refine ⟨X z, hx, K z, k4, hsym, k2, k3, eq_of_support (hat z hz) hν fun w hw => ?_⟩
  rcases Finset.mem_union.1 hw with hu | hv
  · have h3 := hYM w hu
    simp only [Y] at h3
    rw [hint, hint', hbU _ w hu, hbU _ w hu, hsupp w hu,
      Finset.sum_congr rfl fun v hv => by rw [hVeq v hv]] at h3
    linarith
  · exact hVeq w hv

end PlanarPacking
