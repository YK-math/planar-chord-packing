module
public import PlanarPacking.Concrete

/-!
# Many separated solutions for all measures in an open set
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

namespace Between
variable {r R : ℝ} {K : Set Plane} (B : Between r R K)
include B

theorem le_outerRadius : r ≤ outerRadius K := by
  have h : r • dir 0 ∈ K := B.lower (by rw [mem_closedBall_zero_iff, norm_smul_dir B.pos.le])
  have := norm_le_outerRadius (fun y hy => B.norm_le hy) h
  rwa [norm_smul_dir B.pos.le] at this

theorem outerRadius_pos : 0 < outerRadius K := B.pos.trans_le B.le_outerRadius

theorem interior_nonempty : (interior K).Nonempty :=
  ⟨0, mem_interior.2 ⟨Metric.ball 0 r, Metric.ball_subset_closedBall.trans B.lower,
    Metric.isOpen_ball, Metric.mem_ball_self B.pos⟩⟩

/-- The body as an element of the type of convex bodies. -/
noncomputable def body : ConvexBody Plane where
  carrier := K
  convex' := B.convex
  isCompact' := B.isCompact
  nonempty' := ⟨0, B.zero_mem⟩

theorem coe_body : (B.body : Set Plane) = K := rfl

end Between

/-- The normalised shape changes little if the body changes little. -/
theorem shape_perturb {r r' R η : ℝ} {P K : Set Plane} (hP : Between r R P) (hK : Between r' R K)
    (hη : 0 ≤ η) (hη1 : η < 1) (h1 : (1 - η) • P ⊆ K) (h2 : K ⊆ P) :
    Metric.hausdorffDist ((outerRadius P)⁻¹ • P) ((outerRadius K)⁻¹ • K) ≤ η := by
  have hp := hP.outerRadius_pos
  have hk := hK.outerRadius_pos
  have h0 : 0 < 1 - η := by linarith
  have hkp : outerRadius K ≤ outerRadius P := outerRadius_le ⟨0, hK.zero_mem⟩ fun y hy =>
    norm_le_outerRadius (fun y hy => hP.norm_le hy) (h2 hy)
  have hpk : (1 - η) * outerRadius P ≤ outerRadius K := by
    rw [mul_comm, ← le_div_iff₀ h0]
    refine outerRadius_le ⟨0, hP.zero_mem⟩ fun y hy => ?_
    rw [le_div_iff₀ h0, mul_comm, ← Real.norm_of_nonneg h0.le, ← norm_smul]
    exact norm_le_outerRadius (fun y hy => hK.norm_le hy) (h1 (smul_mem_smul_set hy))
  set a := outerRadius P
  set b := outerRadius K
  have hd : ∀ (s : ℝ) (x : Plane), 1 - η ≤ s → s ≤ 1 → ‖x‖ ≤ 1 → dist x (s • x) ≤ η := by
    intro s x hs1 hs2 hx
    have : x - s • x = (1 - s) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ (1 - s) * 1 := by gcongr
      _ ≤ η := by linarith
  have hn : ∀ {c : ℝ} {A : Set Plane} {y : Plane}, 0 < c → ‖y‖ ≤ c → ‖c⁻¹ • y‖ ≤ 1 := by
    intro c A y hc hy
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_eq_div, div_le_one hc]
    exact hy
  refine Metric.hausdorffDist_le_of_mem_dist hη ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨b⁻¹ • ((1 - η) • y), smul_mem_smul_set (h1 (smul_mem_smul_set hy)), ?_⟩
    have e : b⁻¹ • ((1 - η) • y) = ((1 - η) * a / b) • (a⁻¹ • y) := by
      simp only [smul_smul]; congr 1; field_simp
    simp only
    rw [e]
    refine hd _ _ ?_ ((div_le_one hk).2 hpk)
      (hn (A := P) hp (norm_le_outerRadius (fun y hy => hP.norm_le hy) hy))
    rw [le_div_iff₀ hk]; gcongr
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨a⁻¹ • y, smul_mem_smul_set (h2 hy), ?_⟩
    have e : a⁻¹ • y = (b / a) • (b⁻¹ • y) := by
      simp only [smul_smul]; congr 1; field_simp
    simp only
    rw [e]
    exact hd _ _ ((le_div_iff₀ hp).2 hpk) ((div_le_one hp).2 hkp)
      (hn (A := K) hk (norm_le_outerRadius (fun y hy => hK.norm_le hy) hy))

theorem Between.edist_ne_top {r R r' R' : ℝ} {A B : Set Plane} (hA : Between r R A)
    (hB : Between r' R' B) (a b : ℝ) (U V : Plane ≃ₗᵢ[ℝ] Plane) :
    Metric.hausdorffEDist (U '' (a • A)) (V '' (b • B)) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    ⟨_, mem_image_of_mem _ (smul_mem_smul_set hA.zero_mem)⟩
    ⟨_, mem_image_of_mem _ (smul_mem_smul_set hB.zero_mem)⟩
    ((hA.isCompact.smul a).image U.continuous).isBounded
    ((hB.isCompact.smul b).image V.continuous).isBounded

/-- Separation of the shapes persists. -/
theorem separated_perturb {r r' R η d : ℝ} {P K P' K' : Set Plane} (hP : Between r R P)
    (hK : Between r' R K) (hP' : Between r R P') (hK' : Between r' R K') (hη : 0 ≤ η) (hη1 : η < 1)
    (h1 : (1 - η) • P ⊆ K) (h2 : K ⊆ P) (h1' : (1 - η) • P' ⊆ K') (h2' : K' ⊆ P')
    (h : ∀ U : Plane ≃ₗᵢ[ℝ] Plane,
      d ≤ Metric.hausdorffDist ((outerRadius P)⁻¹ • P) (U '' ((outerRadius P')⁻¹ • P'))) :
    d - 2 * η ≤ shapeDist K K' := by
  refine le_ciInf fun U => ?_
  have a1 := shape_perturb hP hK hη hη1 h1 h2
  have a2 := shape_perturb hP' hK' hη hη1 h1' h2'
  rw [← Metric.hausdorffDist_image U.isometry, Metric.hausdorffDist_comm] at a2
  have e1 := hP.edist_ne_top hK (outerRadius P)⁻¹ (outerRadius K)⁻¹ (.refl ℝ _) (.refl ℝ _)
  have e2 := hK'.edist_ne_top hP' (outerRadius K')⁻¹ (outerRadius P')⁻¹ U U
  simp only [LinearIsometryEquiv.coe_refl, image_id] at e1
  have t1 := Metric.hausdorffDist_triangle (u := U '' ((outerRadius P')⁻¹ • P')) e1
  have t2 := Metric.hausdorffDist_triangle' (s := (outerRadius K)⁻¹ • K) e2
  linarith [h U]

/-- The open set of measures attached to finitely many test functions. -/
def nbhd (U : Finset Plane) (M ρ ε : ℝ) : Set (FiniteMeasure Plane) :=
  {μ | (∀ u ∈ U, |∫ y, bump ρ u y ∂(μ : Measure Plane) - M| < ε) ∧
    ∫ y, gap U y ∂(μ : Measure Plane) < ε}

theorem continuous_test {φ : Plane → ℝ} (hφ : Continuous φ) (h : ∀ y, |φ y| ≤ 1) :
    Continuous fun μ : FiniteMeasure Plane => ∫ y, φ y ∂(μ : Measure Plane) :=
  FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ 1 h)

theorem isOpen_nbhd (U : Finset Plane) (M ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsOpen (nbhd U M ρ ε) := by
  have : nbhd U M ρ ε = (⋂ u ∈ U, {μ : FiniteMeasure Plane |
      |∫ y, bump ρ u y ∂(μ : Measure Plane) - M| < ε}) ∩
      {μ | ∫ y, gap U y ∂(μ : Measure Plane) < ε} := by
    ext μ; simp [nbhd]
  rw [this]
  refine (isOpen_biInter_finset fun u _ => ?_).inter ?_
  · exact isOpen_lt ((continuous_test (continuous_bump ρ u) (bump_abs hρ u)).sub
      continuous_const).abs continuous_const
  · exact isOpen_lt (continuous_test (continuous_gap U) (gap_abs U)) continuous_const

theorem equalMass_eq {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 8 * m * Δ = π) (M : ℝ) :
    equalMass (8 * m) M =
      ∑ j : Fin (16 * m), ENNReal.ofReal M • dirac (dir (((j : ℕ) : ℝ) * Δ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine Fintype.sum_equiv (finCongr (by ring)) _ _ fun j => ?_
  simp only [finCongr_apply, Fin.val_cast]
  congr 3
  rw [← hΔ]; push_cast; field_simp

theorem equalMass_carried {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 8 * m * Δ = π) (M : ℝ) :
    equalMass (8 * m) M (dirs m Δ : Set Plane)ᶜ = 0 := by
  rw [equalMass_eq hm hΔ, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : dir (((j : ℕ) : ℝ) * Δ) ∈ dirs m Δ := mem_dirs.2 ⟨j, j.2, rfl⟩
  rw [Measure.smul_apply, dirac_apply' _ (Finset.measurableSet _).compl]
  simp [h]

theorem equalMass_mem {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 8 * m * Δ = π) {M ρ ε : ℝ} (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hε : 0 < ε)
    (hsep : ∀ u ∈ dirs m Δ, ∀ u' ∈ dirs m Δ, u ≠ u' → ρ ≤ ‖u - u'‖) :
    (⟨equalMass (8 * m) M, inferInstance⟩ : FiniteMeasure Plane) ∈ nbhd (dirs m Δ) M ρ ε := by
  have hc := equalMass_carried hm hΔ M
  have hne : (dirs m Δ).Nonempty := ⟨_, mem_dirs.2 ⟨0, by omega, rfl⟩⟩
  constructor
  · intro u hu
    have h1 : (equalMass (8 * m) M).real {u} = M := by
      obtain ⟨j, hj, rfl⟩ := mem_dirs.1 hu
      rw [measureReal_def, equalMass_eq hm hΔ, Measure.finsetSum_apply,
        Finset.sum_eq_single (⟨j, hj⟩ : Fin (16 * m))]
      · simp [hM]
      · intro j' _ hne
        have : dir (((j' : ℕ) : ℝ) * Δ) ≠ dir ((j : ℝ) * Δ) := fun h =>
          hne (dir_injOn hm hΔ (a₂ := ⟨j, hj⟩) h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [FiniteMeasure.toMeasure_mk, atom_eq hρ hsep hc hu, h1]
    simpa using hε
  · rw [FiniteMeasure.toMeasure_mk, integral_of_support hc,
      Finset.sum_eq_zero fun u hu => by rw [(gap_eq_zero hne).2 hu, mul_zero]]
    exact hε

end PlanarPacking
