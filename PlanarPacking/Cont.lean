module
public import PlanarPacking.Mass

/-!
# Continuity of the edge masses in the parameters
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real

theorem ae_affine_ne {a b : ℝ} (c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ p : ℝ × ℝ, a * p.1 + b * p.2 ≠ c := by
  have hm : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h0 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
    rw [volume_eq_prod, Measure.measure_prod_null hm]
    by_cases hb : b = 0
    · have ha : a ≠ 0 := h.resolve_right (not_not.2 hb)
      have : ∀ᵐ v : ℝ, v ≠ c / a := by simp [ae_iff]
      filter_upwards [this] with v hv
      have : Prod.mk v ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = ∅ := by
        ext u
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, hb]
        intro hh
        exact hv (by rw [eq_div_iff ha]; linarith)
      rw [this]; simp
    · refine Eventually.of_forall fun v => ?_
      refine Set.Subsingleton.measure_zero (fun u hu u' hu' => ?_) _
      simp only [mem_preimage, mem_ofPred_eq] at hu hu'
      exact mul_left_cancel₀ hb (by linarith)
  exact measure_eq_zero_iff_ae_notMem.1 h0

theorem ae_affine_ne' {a : ℝ} (c : ℝ) (h : a ≠ 0) : ∀ᵐ w : ℝ, a * w ≠ c := by
  have : ∀ᵐ v : ℝ, v ≠ c / a := by simp [ae_iff]
  filter_upwards [this] with v hv hh
  exact hv (by rw [eq_div_iff h]; linarith)

/-- The defect of the constraint `j` at the point `y`, in the frame of the group `(k, i)`. -/
noncomputable def defect (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i : Fin 3)
    (j : ℤ) (y : ℝ × ℝ) : ℝ :=
  y.1 * cos ((j - ctr W k i - X k i 1) * Δ) + y.2 * sin ((j - ctr W k i - X k i 1) * Δ) -
    hval β Δ W X j

theorem Scale.mem_frame_iff {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
    (S : Scale B β Δ m W X) {k : ℤ} {i : Fin 3} {y : ℝ × ℝ} :
    y ∈ frameBody β Δ W X k i ↔ ∀ j : Fin (16 * m), defect β Δ W X k i (j : ℕ) y ≤ 0 := by
  constructor
  · intro h j
    exact sub_nonpos.2 (h _)
  · intro h
    rw [← S.mem_frame']
    intro j
    simp only [inner_toPl]
    have h1 := sub_nonpos.1 (h j)
    have e : ((((j : ℕ) : ℤ) : ℝ) - ctr W k i - X k i 1) * Δ =
        ((j : ℕ) : ℝ) * Δ - (ctr W k i + X k i 1) * Δ := by push_cast; ring
    rw [e, cos_sub, sin_sub] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [rot]; ring

theorem defect_edgePt (β Δ : ℝ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ) (k : ℤ) (i : Fin 3)
    (j : ℤ) (r R τ w : ℝ) :
    defect β Δ W X k i j (edgePt R τ ((r - X k i 1) * Δ) w) =
      sin ((j - ctr W k i - r) * Δ) * w - (hval β Δ W X j -
        R * cos ((j - ctr W k i - X k i 1) * Δ) + τ * cos ((j - ctr W k i - r) * Δ)) := by
  have e : (j - ctr W k i - r) * Δ = (j - ctr W k i - X k i 1) * Δ - (r - X k i 1) * Δ := by ring
  rw [e, cos_sub, sin_sub, defect, edgePt]
  ring

variable {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]

theorem continuous_height {β Δ : ℝ} {x : E → Fin 3 → ℝ} (hx : ∀ c, Continuous fun e => x e c)
    (p : ℝ) : Continuous fun e => height β Δ (x e) p := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  unfold height
  by_cases h : p = 0
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

theorem continuousOn_edge {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : E → ℤ → Fin 3 → Fin 3 → ℝ}
    {D : Set E} (hX : ∀ k i c, Continuous fun e => X e k i c)
    (S : ∀ e ∈ D, Scale B β Δ m W (X e)) (k : ℤ) (i : Fin 3) (j₀ : Fin (16 * m)) (r : ℝ)
    {τ : E → ℝ} (hτ : Continuous τ) (hj : ((j₀ : ℕ) : ℝ) = ctr W k i + r)
    (hh : ∀ e, hval β Δ W (X e) (j₀ : ℕ) =
      (1 + X e k i 0 / β) * cos ((r - X e k i 1) * Δ) - τ e)
    (hd : ∀ e ∈ D, ∀ z, integrand β Δ (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ)
      (frameBody β Δ W (X e) k i) z ≤ major B z) :
    ContinuousOn (fun e => ∫ z, integrand β Δ (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ)
      (frameBody β Δ W (X e) k i) z) D := by
  intro e₀ he₀
  have S₀ := S e₀ he₀
  have hβ := (S₀.adm 0 0).pos
  have hΔ := S₀.Δpos
  have hc : 0 < β * Δ := mul_pos hβ hΔ
  have hx0 := hX k i 0
  have hx1 := hX k i 1
  have hv : ∀ j, Continuous fun e => hval β Δ W (X e) j := fun j =>
    continuous_height (fun c => hX _ _ c) _
  refine tendsto_integral_filter_of_dominated_convergence (major B) ?_ ?_ (integrable_major B) ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (measurable_integrand _ _ _ _ _ ((S e he).localHyp k i).meas).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integrand_nonneg _ _ _ _ _ _ _)]
    exact hd e he z
  -- the exceptional set of the edge variable
  have a1 : ∀ j : Fin (16 * m), j ≠ j₀ → ∀ᵐ ω : ℝ, defect β Δ W (X e₀) k i (j : ℕ)
      (edgePt (1 + X e₀ k i 0 / β) (τ e₀) ((r - X e₀ k i 1) * Δ) (ω / (β * Δ))) ≠ 0 := by
    intro j hjj
    have ang : ((((j : ℕ) : ℤ) : ℝ) - ctr W k i - r) * Δ = (((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) : ℤ) * Δ := by
      push_cast; rw [hj]; ring
    by_cases hs : sin ((((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) : ℤ) * Δ) = 0
    · obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
      have hn' : n * (8 * m) = ((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) := by
        have : ((n * (8 * m) : ℤ) : ℝ) * Δ = ((((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) : ℤ) : ℝ) * Δ := by
          rw [← hn, ← S₀.hΔ]; push_cast; ring
        exact_mod_cast mul_right_cancel₀ hΔ.ne' this
      have hj1 := j.2
      have hj2 := j₀.2
      have hne : (j : ℕ) ≠ j₀ := fun h => hjj (Fin.ext h)
      have hm : (0 : ℤ) < 8 * m := by have := S₀.hm; omega
      have b1 : n < 2 := by
        by_contra hcon
        push Not at hcon
        have : 2 * (8 * m : ℤ) ≤ n * (8 * m) := by gcongr
        omega
      have b2 : -2 < n := by
        by_contra hcon
        push Not at hcon
        have : n * (8 * m : ℤ) ≤ -2 * (8 * m) := by gcongr
        omega
      have b3 : n ≠ 0 := by rintro rfl; omega
      have hcos : cos ((((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) : ℤ) * Δ) = -1 := by
        rw [← hn]
        rcases (by omega : n = 1 ∨ n = -1) with h | h <;> simp [h]
      have hval_eq : hval β Δ W (X e₀) (j : ℕ) = hval β Δ W (X e₀) (j₀ : ℕ) := by
        rw [← S₀.hval_period_int (j₀ : ℕ) n]
        congr 1; linarith
      refine Eventually.of_forall fun ω => ?_
      rw [defect_edgePt, ang, hs, hcos]
      have e : ((((j : ℕ) : ℤ) : ℝ) - ctr W k i - X e₀ k i 1) * Δ =
          (((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) : ℤ) * Δ + (r - X e₀ k i 1) * Δ := by
        push_cast; rw [hj]; ring
      have h1 := S₀.hval_pos (j₀ : ℕ)
      rw [e, cos_add, hs, hcos, hval_eq]
      rw [hh e₀] at h1 ⊢
      intro h2
      linarith
    · have := ae_affine_ne' (a := sin ((((j : ℕ) : ℤ) - ((j₀ : ℕ) : ℤ) : ℤ) * Δ) / (β * Δ))
        (hval β Δ W (X e₀) (j : ℕ) - (1 + X e₀ k i 0 / β) *
          cos ((((j : ℕ) : ℤ) - ctr W k i - X e₀ k i 1) * Δ) +
          τ e₀ * cos ((((j : ℕ) : ℤ) - ctr W k i - r) * Δ)) (div_ne_zero hs hc.ne')
      filter_upwards [this] with ω hω h2
      rw [defect_edgePt, sub_eq_zero] at h2
      refine hω (Eq.trans ?_ h2)
      rw [ang]; ring
  have a2 : ∀ j : Fin (16 * m), ∀ᵐ p : ℝ × ℝ, defect β Δ W (X e₀) k i (j : ℕ)
      (locPt β Δ (1 + X e₀ k i 0 / β) p.1 p.2) ≠ 0 := by
    intro j
    set α := ((((j : ℕ) : ℤ) : ℝ) - ctr W k i - X e₀ k i 1) * Δ with hα
    have hne : sin α / (β * Δ) ≠ 0 ∨ -cos α / β ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : sin α = 0 := (div_eq_zero_iff.1 hcon.1).resolve_right hc.ne'
      have h2 : cos α = 0 := neg_eq_zero.1 ((div_eq_zero_iff.1 hcon.2).resolve_right hβ.ne')
      have := sin_sq_add_cos_sq α
      rw [h1, h2] at this; norm_num at this
    filter_upwards [ae_affine_ne (hval β Δ W (X e₀) (j : ℕ) - (1 + X e₀ k i 0 / β) * cos α) hne]
      with p hp h2
    apply hp
    simp only [defect, locPt, ← hα] at h2
    linear_combination h2
  have a3 : ∀ᵐ z : ℝ × ℝ × ℝ, (∀ j : Fin (16 * m), j ≠ j₀ → defect β Δ W (X e₀) k i (j : ℕ)
      (edgePt (1 + X e₀ k i 0 / β) (τ e₀) ((r - X e₀ k i 1) * Δ) (z.1 / (β * Δ))) ≠ 0) ∧
      ∀ j : Fin (16 * m), defect β Δ W (X e₀) k i (j : ℕ)
        (locPt β Δ (1 + X e₀ k i 0 / β) z.2.1 z.2.2) ≠ 0 := by
    have b1 : ∀ᵐ ω : ℝ, ∀ j : Fin (16 * m), j ≠ j₀ → defect β Δ W (X e₀) k i (j : ℕ)
        (edgePt (1 + X e₀ k i 0 / β) (τ e₀) ((r - X e₀ k i 1) * Δ) (ω / (β * Δ))) ≠ 0 :=
      ae_all_iff.2 fun j => by
        by_cases h : j = j₀
        · simp [h]
        · filter_upwards [a1 j h] with ω hω _ using hω
    have b2 := ae_all_iff.2 a2
    exact (quasiMeasurePreserving_fst.ae b1).and (quasiMeasurePreserving_snd.ae b2)
  filter_upwards [a3] with z hz
  obtain ⟨ω, v, u⟩ := z
  obtain ⟨hz1, hz2⟩ := hz
  have c1 : Continuous fun e => edgePt (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ)
      (ω / (β * Δ)) := by unfold edgePt; fun_prop
  have c2 : Continuous fun e => locPt β Δ (1 + X e k i 0 / β) v u := by unfold locPt; fun_prop
  have cd : ∀ (j : ℤ) {y : E → ℝ × ℝ}, Continuous y →
      Continuous fun e => defect β Δ W (X e) k i j (y e) := fun j y hy => by
    have := hv j
    unfold defect; fun_prop
  have sign : ∀ {f : E → ℝ}, Continuous f → f e₀ ≠ 0 → ∀ᶠ e in 𝓝[D] e₀, (f e ≤ 0 ↔ f e₀ ≤ 0) := by
    intro f hf h0
    have ht := (hf.tendsto e₀).mono_left (nhdsWithin_le_nhds (s := D))
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [ht.eventually_lt_const h] with e he using iff_of_true he.le h.le
    · filter_upwards [ht.eventually_const_lt h] with e he using
        iff_of_false (not_le.2 he) (not_le.2 h)
  have d0 : ∀ e, defect β Δ W (X e) k i (j₀ : ℕ)
      (edgePt (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ) (ω / (β * Δ))) = 0 := by
    intro e
    have ang : ((((j₀ : ℕ) : ℤ) : ℝ) - ctr W k i - r) * Δ = 0 := by push_cast; rw [hj]; ring
    have ang2 : ((((j₀ : ℕ) : ℤ) : ℝ) - ctr W k i - X e k i 1) * Δ = (r - X e k i 1) * Δ := by
      push_cast; rw [hj]; ring
    rw [defect_edgePt, ang, ang2, hh e]; simp
  have m1 : ∀ᶠ e in 𝓝[D] e₀, (edgePt (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ)
      (ω / (β * Δ)) ∈ frameBody β Δ W (X e) k i ↔ edgePt (1 + X e₀ k i 0 / β) (τ e₀)
        ((r - X e₀ k i 1) * Δ) (ω / (β * Δ)) ∈ frameBody β Δ W (X e₀) k i) := by
    have : ∀ᶠ e in 𝓝[D] e₀, ∀ j : Fin (16 * m), (defect β Δ W (X e) k i (j : ℕ)
        (edgePt (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ) (ω / (β * Δ))) ≤ 0 ↔
        defect β Δ W (X e₀) k i (j : ℕ) (edgePt (1 + X e₀ k i 0 / β) (τ e₀)
          ((r - X e₀ k i 1) * Δ) (ω / (β * Δ))) ≤ 0) := by
      refine eventually_all.2 fun j => ?_
      by_cases h : j = j₀
      · subst h
        exact Eventually.of_forall fun e => by rw [d0, d0]
      · exact sign (cd _ c1) (hz1 j h)
    filter_upwards [this, self_mem_nhdsWithin] with e he heD
    rw [(S e heD).mem_frame_iff, S₀.mem_frame_iff]
    exact forall_congr' he
  have m2 : ∀ᶠ e in 𝓝[D] e₀, (locPt β Δ (1 + X e k i 0 / β) v u ∈ frameBody β Δ W (X e) k i ↔
      locPt β Δ (1 + X e₀ k i 0 / β) v u ∈ frameBody β Δ W (X e₀) k i) := by
    have : ∀ᶠ e in 𝓝[D] e₀, ∀ j : Fin (16 * m), (defect β Δ W (X e) k i (j : ℕ)
        (locPt β Δ (1 + X e k i 0 / β) v u) ≤ 0 ↔
        defect β Δ W (X e₀) k i (j : ℕ) (locPt β Δ (1 + X e₀ k i 0 / β) v u) ≤ 0) :=
      eventually_all.2 fun j => sign (cd _ c2) (hz2 j)
    filter_upwards [this, self_mem_nhdsWithin] with e he heD
    rw [(S e heD).mem_frame_iff, S₀.mem_frame_iff]
    exact forall_congr' he
  by_cases hmem : edgePt (1 + X e₀ k i 0 / β) (τ e₀) ((r - X e₀ k i 1) * Δ) (ω / (β * Δ)) ∈
      frameBody β Δ W (X e₀) k i ∧ locPt β Δ (1 + X e₀ k i 0 / β) v u ∈ frameBody β Δ W (X e₀) k i
  · rw [integrand_of_mem hmem.1 hmem.2]
    have ck : Continuous fun e => ker β (edgePt (1 + X e k i 0 / β) (τ e) ((r - X e k i 1) * Δ)
        (ω / (β * Δ))) (locPt β Δ (1 + X e k i 0 / β) v u) := by
      unfold ker
      refine Continuous.rpow_const ?_ fun e => Or.inr (by positivity)
      exact ((((continuous_fst.comp c1).add (continuous_fst.comp c2)).div_const 2).pow 2).add
        ((((continuous_snd.comp c1).add (continuous_snd.comp c2)).div_const 2).pow 2)
    refine ((ck.tendsto e₀).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [m1, m2] with e h1 h2
    exact (integrand_of_mem (h1.2 hmem.1) (h2.2 hmem.2)).symm
  · rw [integrand_of_not hmem]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [m1, m2] with e h1 h2
    exact (integrand_of_not fun hh => hmem ⟨h1.1 hh.1, h2.1 hh.2⟩).symm

theorem frame_index (β Δ : ℝ) {m : ℕ} {W : ℤ → Bool} (hm : 0 < m) (hW : ∀ k, W (k + m) = W k)
    (k : ℤ) (i : Fin 3) (hk : 0 ≤ k ∧ k < 2 * m) (r : ℕ)
    (hr : r < groupSize (W k) i) : ∃ j₀ : Fin (16 * m),
      ((j₀ : ℕ) : ℝ) = ctr W k i + (r - hsp W k i) ∧
      ∀ X, hval β Δ W X (j₀ : ℕ) = height β Δ (X k i) (r - hsp W k i) := by
  have h0 : ∀ (b : Bool) (i : Fin 3), groupStart b i + groupSize b i ≤ 8 := by decide
  have h1 := h0 (W k) i
  refine ⟨⟨(8 * k + (groupStart (W k) i + r : ℕ)).toNat, by omega⟩, ?_, fun X => ?_⟩
  · have e : (((8 * k + (groupStart (W k) i + r : ℕ)).toNat : ℕ) : ℤ) =
        8 * k + (groupStart (W k) i + r : ℕ) := Int.toNat_of_nonneg (by omega)
    have := ctr_add W k i r
    rw [← e] at this
    simp only
    rw [← Int.cast_natCast, this]; ring
  · have e : (((8 * k + (groupStart (W k) i + r : ℕ)).toNat : ℕ) : ℤ) =
        8 * k + (groupStart (W k) i + r : ℕ) := Int.toNat_of_nonneg (by omega)
    simp only
    rw [e, hval_group β Δ W X k i r hr, size_eq, hsp]

/-- The masses are continuous on the set of admissible parameters. -/
theorem continuousOn_mass {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : E → ℤ → Fin 3 → Fin 3 → ℝ}
    {D : Set E} (p : ℝ) (hX : ∀ k i c, Continuous fun e => X e k i c)
    (S : ∀ e ∈ D, Scale B β Δ m W (X e)) (k : ℤ) (hk : 0 ≤ k ∧ k < 2 * m) (i : Fin 3)
    (c : Fin 3) : ContinuousOn (fun e => mass p β Δ W (X e) k i c) D := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨e₁, he₁⟩
  · exact continuousOn_empty _
  have S₁ := S e₁ he₁
  have hx0 := hX k i 0
  have hx1 := hX k i 1
  have hx2 := hX k i 2
  have hsz := size_hsp W k i
  have ha := hsp_cases W k i
  have hne : hsp W k i ≠ 0 := by rcases ha with h | h <;> rw [h] <;> norm_num
  have h2 := two_le_groupSize (W k) i
  have pw : ∀ {f : E → ℝ} (j₀ : Fin (16 * m)), Continuous f →
      (∀ e, hval β Δ W (X e) (j₀ : ℕ) = f e) → ContinuousOn (fun e => f e ^ (1 - p)) D := by
    intro f j₀ hf h
    refine hf.continuousOn.rpow_const fun e he => Or.inl ?_
    rw [← h e]; exact ((S e he).hval_pos _).ne'
  fin_cases c
  · obtain ⟨j₀, h3, h4⟩ := frame_index β Δ S₁.hm S₁.hW k i hk 0 (by omega)
    have e0 : ((0 : ℕ) : ℝ) - hsp W k i = -hsp W k i := by simp
    rw [e0] at h3 h4
    have h4' : ∀ e, hval β Δ W (X e) (j₀ : ℕ) =
        (1 + X e k i 0 / β) * cos ((-hsp W k i - X e k i 1) * Δ) := fun e => by
      rw [h4, height, if_neg (neg_ne_zero.2 hne), sub_zero]
    refine (pw j₀ (by fun_prop) h4').mul ?_
    refine continuousOn_edge hX S k i j₀ (-hsp W k i) continuous_const h3
      (fun e => by rw [h4', sub_zero]) fun e he z => ?_
    exact dom_left ((S e he).adm k i) ((S e he).localHyp k i) z
  · by_cases hκ : kind (W k) i = true
    · have h5 : hsp W k i = 1 := by rw [hsp, hκ]; rfl
      have h6 : groupSize (W k) i = 3 := by rw [groupSize_eq, hκ]; rfl
      obtain ⟨j₀, h3, h4⟩ := frame_index β Δ S₁.hm S₁.hW k i hk 1 (by omega)
      have e0 : ((1 : ℕ) : ℝ) - hsp W k i = 0 := by rw [h5]; simp
      rw [e0] at h3 h4
      have h4' : ∀ e, hval β Δ W (X e) (j₀ : ℕ) =
          (1 + X e k i 0 / β) * cos (-X e k i 1 * Δ) - X e k i 2 / β := fun e => by
        rw [h4, height, if_pos rfl, zero_sub]
      have h7 := continuousOn_edge hX S k i j₀ 0 (τ := fun e => X e k i 2 / β) (by fun_prop) h3
        (fun e => by rw [h4', zero_sub]) fun e he z => by
          have := dom_central ((S e he).adm k i) ((S e he).localHyp k i) z
          rw [hκ] at this
          simpa [cut] using this
      have h8 := (pw j₀ (by fun_prop) h4').mul h7
      refine h8.congr fun e _ => ?_
      simp [mass, hκ]
    · simp only [mass, hκ]
      simp
      fun_prop
  · obtain ⟨j₀, h3, h4⟩ := frame_index β Δ S₁.hm S₁.hW k i hk (groupSize (W k) i - 1) (by omega)
    have e0 : ((groupSize (W k) i - 1 : ℕ) : ℝ) - hsp W k i = hsp W k i := by
      rw [Nat.cast_sub (by omega), hsz]; push_cast; ring
    rw [e0] at h3 h4
    have h4' : ∀ e, hval β Δ W (X e) (j₀ : ℕ) =
        (1 + X e k i 0 / β) * cos ((hsp W k i - X e k i 1) * Δ) := fun e => by
      rw [h4, height, if_neg hne, sub_zero]
    refine (pw j₀ (by fun_prop) h4').mul ?_
    refine continuousOn_edge hX S k i j₀ (hsp W k i) continuous_const h3
      (fun e => by rw [h4', sub_zero]) fun e he z => ?_
    exact dom_right ((S e he).adm k i) ((S e he).localHyp k i) z

/-- The masses are periodic in the block index. -/
theorem Scale.mass_period {B β Δ : ℝ} {m : ℕ} {W : ℤ → Bool} {X : ℤ → Fin 3 → Fin 3 → ℝ}
    (S : Scale B β Δ m W X) (p : ℝ) (k n : ℤ) (i c : Fin 3) :
    mass p β Δ W X (k + m * n) i c = mass p β Δ W X k i c := by
  have hWn : ∀ n : ℤ, W (k + m * n) = W k := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [← ih, ← S.hW (k + m * n)]; congr 1; ring
    | pred n ih => rw [← ih, ← S.hW (k + m * (-n - 1))]; congr 1; ring
  have hXn : ∀ n : ℤ, X (k + m * n) = X k := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [← ih, ← S.hX (k + m * n)]; congr 1; ring
    | pred n ih => rw [← ih, ← S.hX (k + m * (-n - 1))]; congr 1; ring
  have hc : ctr W (k + m * n) i = ctr W k i + 8 * m * n := by
    simp only [ctr, hWn]; push_cast; ring
  have hK : frameBody β Δ W X (k + m * n) i = frameBody β Δ W X k i := by
    ext y
    simp only [frameBody, mem_ofPred_eq, hXn, hc]
    constructor
    · intro h j
      have := h (j + 8 * m * n)
      rw [S.hval_period_int] at this
      have e : (((j + 8 * m * n : ℤ) : ℝ) - (ctr W k i + 8 * m * n) - X k i 1) =
          j - ctr W k i - X k i 1 := by push_cast; ring
      rwa [e] at this
    · intro h j
      have := h (j + 8 * m * (-n))
      rw [S.hval_period_int] at this
      have e : (((j + 8 * m * (-n) : ℤ) : ℝ) - ctr W k i - X k i 1) =
          j - (ctr W k i + 8 * m * n) - X k i 1 := by push_cast; ring
      rwa [e] at this
  simp only [mass, hsp, hWn, hXn, hK]

end PlanarPacking
