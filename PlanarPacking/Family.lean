module
public import PlanarPacking.Persist
public import PlanarPacking.Brouwer

/-!
# Persistence of the solutions of a family of polygons: the discrete case
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

/-- A family of symmetric polygons `polyF U (h x)` with parameters `x` in a box, together with a
corrected map `T` which sends the parameters and approximate values of the masses to the box. -/
structure Family (p q r R M ρ ε₀ : ℝ) {Z : Type*} [Fintype Z] (lo hi : Z → ℝ) (U : Finset Plane)
    (h : (Z → ℝ) → Plane → ℝ) (T : (Z → ℝ) → (Plane → ℝ) → Z → ℝ) : Prop where
  hq : 3 < q
  hρ : 0 < ρ
  hε : 0 < ε₀
  hlo : lo ≤ hi
  norm : ∀ u ∈ U, ‖u‖ = 1
  neg : ∀ u ∈ U, -u ∈ U
  nonempty : U.Nonempty
  sep : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → ρ ≤ ‖u - u'‖
  cont : ∀ u ∈ U, ContinuousOn (fun x => h x u) (Icc lo hi)
  even : ∀ x ∈ Icc lo hi, ∀ u ∈ U, h x (-u) = h x u
  between : ∀ x ∈ Icc lo hi, Between r R (polyF U (h x))
  attained : ∀ x ∈ Icc lo hi, ∀ u ∈ U, supp (polyF U (h x)) u = h x u
  contT : ∀ (x : ℕ → Z → ℝ) (y : ℕ → Plane → ℝ) (x₀ : Z → ℝ) (y₀ : Plane → ℝ),
    Tendsto x atTop (𝓝 x₀) → (∀ u ∈ U, Tendsto (fun n => y n u) atTop (𝓝 (y₀ u))) →
    Tendsto (fun n => T (x n) (y n)) atTop (𝓝 (T x₀ y₀))
  self : ∀ x ∈ Icc lo hi, ∀ y : Plane → ℝ,
    (∀ u ∈ U, |y u - (chordMeasure p q (polyF U (h x))).real {u}| ≤ ε₀) → T x y ∈ Icc lo hi
  fixed : ∀ x ∈ Icc lo hi, ∀ y : Plane → ℝ, (∀ u ∈ U, y (-u) = y u) → T x y = x →
    ∀ u ∈ U, y u = M

namespace Family
variable {p q r R M ρ ε₀ : ℝ} {Z : Type*} [Fintype Z] {lo hi : Z → ℝ} {U : Finset Plane}
    {h : (Z → ℝ) → Plane → ℝ} {T : (Z → ℝ) → (Plane → ℝ) → Z → ℝ}
    (F : Family p q r R M ρ ε₀ lo hi U h T)
include F

theorem h_ge {x : Z → ℝ} (hx : x ∈ Icc lo hi) {u : Plane} (hu : u ∈ U) : r ≤ h x u := by
  rw [← F.attained x hx u hu]; exact (F.between x hx).r_le_supp (F.norm u hu)

theorem r_pos : 0 < r := (F.between lo (left_mem_Icc.2 F.hlo)).pos

theorem R_pos : 0 < R := (F.between lo (left_mem_Icc.2 F.hlo)).R_pos

theorem h_tendsto {x : ℕ → Z → ℝ} (hx : ∀ n, x n ∈ Icc lo hi) {x₀ : Z → ℝ} (hx₀ : x₀ ∈ Icc lo hi)
    (hlim : Tendsto x atTop (𝓝 x₀)) {u : Plane} (hu : u ∈ U) :
    Tendsto (fun n => h (x n) u) atTop (𝓝 (h x₀ u)) :=
  (F.cont u hu x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hx⟩)

theorem conv {x : ℕ → Z → ℝ} (hx : ∀ n, x n ∈ Icc lo hi) {x₀ : Z → ℝ} (hx₀ : x₀ ∈ Icc lo hi)
    (hlim : Tendsto x atTop (𝓝 x₀)) : Conv (fun n => polyF U (h (x n))) (polyF U (h x₀)) :=
  conv_polyF (fun _ hu => F.r_pos.trans_le (F.h_ge hx₀ hu)) fun _ hu => F.h_tendsto hx hx₀ hlim hu

theorem atom {x : Z → ℝ} (hx : x ∈ Icc lo hi) :
    chordMeasure p q (polyF U (h x)) (U : Set Plane)ᶜ = 0 :=
  (polyF_atom p q F.norm fun _ hu => F.r_pos.trans_le (F.h_ge hx hu)).1

/-- The masses near the normals are uniformly continuous. -/
theorem masses_close {u : Plane} (hu : u ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc lo hi, ∀ K, Between (r / 2) R K →
      (1 - δ) • polyF U (h x) ⊆ K → K ⊆ polyF U (h x) →
      |∫ y, bump ρ u y ∂chordMeasure p q K - (chordMeasure p q (polyF U (h x))).real {u}| ≤ ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨δ, hδ, hn⟩ := exists_seq_forall_of_frequently hcon
  push Not at hn
  choose x hx K hK h1 h2 h3 using hn
  obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  have B₀ := F.between x₀ hx₀
  have hc := F.conv (fun n => hx (φ n)) hx₀ hlim
  have hcK : Conv (fun n => K (φ n)) (polyF U (h x₀)) :=
    conv_sandwich (fun n => F.between _ (hx (φ n))) hc
      ((tendsto_nhdsWithin_iff.1 hδ).1.comp hφ.tendsto_atTop) (fun n => h1 _) fun n => h2 _
  have t1 := tendsto_integral_chordMeasure (fun n => hK (φ n)) B₀.weaken hcK p F.hq
    (continuous_bump ρ u) (bump_abs F.hρ u)
  have t2 := tendsto_integral_chordMeasure (fun n => F.between _ (hx (φ n))) B₀ hc p F.hq
    (continuous_bump ρ u) (bump_abs F.hρ u)
  have t3 := (t1.sub t2).abs
  rw [sub_self, abs_zero] at t3
  obtain ⟨n, hn⟩ := (t3.eventually (gt_mem_nhds hε)).exists
  refine absurd hn (not_lt.2 ?_)
  haveI := (F.between _ (hx (φ n))).isFiniteMeasure_chordMeasure p F.hq.le
  rw [atom_eq F.hρ F.sep (F.atom (hx (φ n))) hu]
  exact (h3 (φ n)).le

/-- A body with the same support values at the normals and almost no mass elsewhere is close to the
polygon. -/
theorem body_close {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc lo hi, ∀ K, Between (r / 2) R K →
      (∀ u ∈ U, supp K u = h x u) → ∫ y, gap U y ∂chordMeasure p q K ≤ ε →
      (1 - δ) • polyF U (h x) ⊆ K := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ε, hε, hn⟩ := exists_seq_forall_of_frequently hcon
  push Not at hn
  choose x hx K hK h1 h2 h3 using hn
  obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨K₀, B₀, ψ, hψ, hc⟩ := exists_conv_subseq fun n => hK (φ n)
  have hlim' : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 x₀) := hlim.comp hψ.tendsto_atTop
  have hφψ : Tendsto (fun n => φ (ψ n)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have t1 := tendsto_integral_chordMeasure (fun n => hK (φ (ψ n))) B₀ hc p F.hq
    (continuous_gap U) (gap_abs U)
  have t2 : ∫ y, gap U y ∂chordMeasure p q K₀ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' t1 ((tendsto_nhdsWithin_iff.1 hε).1.comp hφψ)
      fun n => h2 _) (integral_nonneg fun y => gap_nonneg U y)
  haveI := B₀.isFiniteMeasure_chordMeasure p F.hq.le
  have t3 : chordMeasure p q K₀ (U : Set Plane)ᶜ = 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun y => gap_nonneg U y)
      (Integrable.of_bound (continuous_gap U).aestronglyMeasurable 1
        (Eventually.of_forall fun y => gap_abs U y))] at t2
    refine measure_eq_zero_iff_ae_notMem.2 (t2.mono fun y hy hyU => ?_)
    exact hyU ((gap_eq_zero F.nonempty).1 hy)
  have t4 : polyF U (h x₀) ⊆ K₀ := by
    intro z hz
    refine B₀.mem_of_supp p F.hq.le U.finite_toSet.measurableSet t3 fun u hu => ?_
    have e : supp K₀ u = h x₀ u := by
      refine tendsto_nhds_unique (supp_tendsto (fun n => hK (φ (ψ n))) B₀ hc u) ?_
      refine (F.h_tendsto (fun n => hx (φ (ψ n))) hx₀ hlim' hu).congr fun n => ?_
      exact (h1 _ u hu).symm
    rw [e]; exact hz u hu
  have ht : 1 - δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨n, hn1, hn2⟩ := ((F.conv (fun n => hx (φ (ψ n))) hx₀ hlim' _ ht).and (hc _ ht)).exists
  apply h3 (φ (ψ n))
  refine ((F.between _ (hx _)).smul_mono (by linarith) (b := (1 - δ / 2) * (1 - δ / 2)) ?_).trans ?_
  · nlinarith [sq_nonneg δ]
  · rw [← smul_smul]
    exact (smul_set_mono (hn1.2.trans t4)).trans hn2.1

open scoped Classical in
/-- Support values of the polygons with additional normals `V`. -/
noncomputable def _root_.PlanarPacking.cutH (U : Finset Plane) (h : (Z → ℝ) → Plane → ℝ) (δ : ℝ)
    (x : Z → ℝ) (t : Plane → ℝ) (w : Plane) : ℝ :=
  if w ∈ U then h x w else
    min (supp (polyF U (h x)) w + δ * (1 - 2 * t w))
      (supp (polyF U (h x)) (-w) + δ * (1 - 2 * t (-w)))

section cut
variable {V : Finset Plane} (hV : ∀ v ∈ V, ‖v‖ = 1) (hVn : ∀ v ∈ V, -v ∈ V) (hUV : Disjoint U V)
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r / 2)

section
variable {x : Z → ℝ} (hx : x ∈ Icc lo hi) {t : Plane → ℝ}
include hx

omit F hx in
theorem _root_.PlanarPacking.cutH_mem {u : Plane} (hu : u ∈ U) : cutH U h δ x t u = h x u := by
  simp [cutH, hu]

theorem sym : ∀ y ∈ polyF U (h x), -y ∈ polyF U (h x) := by
  intro y hy u hu
  rw [inner_neg_left, ← inner_neg_right, ← F.even x hx u hu]
  exact hy _ (F.neg u hu)

theorem suppP_neg (v : Plane) : supp (polyF U (h x)) (-v) = supp (polyF U (h x)) v :=
  (F.between x hx).supp_neg (F.sym hx) v

theorem cutH_neg (w : Plane) : cutH U h δ x t (-w) = cutH U h δ x t w := by
  by_cases hw : w ∈ U
  · rw [cutH_mem hw, cutH_mem (F.neg w hw), F.even x hx w hw]
  · have hw' : -w ∉ U := fun h => hw (by simpa using F.neg _ h)
    simp only [cutH, if_neg hw, if_neg hw', neg_neg]
    rw [min_comm]

include hV hδ hδr in
/-- The cut polygon. -/
theorem cut_between [DecidableEq Plane] (ht : ∀ w, t w ≤ 1) :
    (∀ w ∈ U ∪ V, 0 < cutH U h δ x t w) ∧
    (1 - δ / r) • polyF U (h x) ⊆ polyF (U ∪ V) (cutH U h δ x t) ∧
    polyF (U ∪ V) (cutH U h δ x t) ⊆ polyF U (h x) ∧
    Between (r / 2) R (polyF (U ∪ V) (cutH U h δ x t)) := by
  have B := F.between x hx
  have hr := B.pos
  have hc : 1 / 2 ≤ 1 - δ / r := by
    have : δ / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
    linarith
  have key : ∀ w ∈ V, w ∉ U → supp (polyF U (h x)) w - δ ≤ cutH U h δ x t w := by
    intro w _ hwU
    simp only [cutH, if_neg hwU]
    have h1 := mul_le_mul_of_nonneg_left (ht w) hδ.le
    have h2 := mul_le_mul_of_nonneg_left (ht (-w)) hδ.le
    rw [F.suppP_neg hx]
    refine le_min ?_ ?_ <;> linarith
  have h1 : ∀ w ∈ U ∪ V, 0 < cutH U h δ x t w := by
    intro w hw
    by_cases hwU : w ∈ U
    · rw [cutH_mem hwU]; exact hr.trans_le (F.h_ge hx hwU)
    · have hwV : w ∈ V := (Finset.mem_union.1 hw).resolve_left hwU
      have := B.r_le_supp (hV w hwV)
      linarith [key w hwV hwU]
  have h2 : (1 - δ / r) • polyF U (h x) ⊆ polyF (U ∪ V) (cutH U h δ x t) := by
    rintro _ ⟨y, hy, rfl⟩ w hw
    simp only
    rw [real_inner_smul_left]
    by_cases hwU : w ∈ U
    · rw [cutH_mem hwU]
      have h3 := mul_le_mul_of_nonneg_left (hy w hwU) (by linarith : (0 : ℝ) ≤ 1 - δ / r)
      have h4 : 0 ≤ δ / r * h x w := mul_nonneg (by positivity) (hr.le.trans (F.h_ge hx hwU))
      linarith
    · have hwV : w ∈ V := (Finset.mem_union.1 hw).resolve_left hwU
      refine le_trans ?_ (key w hwV hwU)
      have h3 := mul_le_mul_of_nonneg_left (B.le_supp hy w) (by linarith : (0 : ℝ) ≤ 1 - δ / r)
      have h4 : δ ≤ δ / r * supp (polyF U (h x)) w := by
        have := mul_le_mul_of_nonneg_left (B.r_le_supp (hV w hwV)) (by positivity : 0 ≤ δ / r)
        rwa [div_mul_cancel₀ _ hr.ne'] at this
      linarith
  have h3 : polyF (U ∪ V) (cutH U h δ x t) ⊆ polyF U (h x) := by
    intro y hy u hu
    have := hy u (Finset.mem_union_left _ hu)
    rwa [cutH_mem hu] at this
  exact ⟨h1, h2, h3, B.of_sandwich hc h2 h3 (convex_polyF _ _) (isClosed_polyF _ _)⟩

include hVn in
theorem cut_sym [DecidableEq Plane] : ∀ y ∈ polyF (U ∪ V) (cutH U h δ x t),
    -y ∈ polyF (U ∪ V) (cutH U h δ x t) := by
  intro y hy w hw
  rw [inner_neg_left, ← inner_neg_right, ← F.cutH_neg hx w]
  refine hy _ ?_
  rcases Finset.mem_union.1 hw with h | h
  · exact Finset.mem_union_left _ (F.neg w h)
  · exact Finset.mem_union_right _ (hVn w h)

end

theorem cutH_tendsto {x : ℕ → Z → ℝ} (hx : ∀ n, x n ∈ Icc lo hi) {x₀ : Z → ℝ}
    (hx₀ : x₀ ∈ Icc lo hi) (hlim : Tendsto x atTop (𝓝 x₀)) {t : ℕ → Plane → ℝ} {t₀ : Plane → ℝ}
    (ht : ∀ w, Tendsto (fun n => t n w) atTop (𝓝 (t₀ w))) (w : Plane) :
    Tendsto (fun n => cutH U h δ (x n) (t n) w) atTop (𝓝 (cutH U h δ x₀ t₀ w)) := by
  by_cases hw : w ∈ U
  · simp_rw [cutH_mem hw]; exact F.h_tendsto hx hx₀ hlim hw
  · simp only [cutH, if_neg hw]
    have hs := supp_tendsto (fun n => F.between _ (hx n)) (F.between _ hx₀) (F.conv hx hx₀ hlim)
    exact ((hs w).add ((((ht w).const_mul 2).const_sub 1).const_mul δ)).min
      ((hs (-w)).add ((((ht (-w)).const_mul 2).const_sub 1).const_mul δ))

end cut

end Family

end PlanarPacking
