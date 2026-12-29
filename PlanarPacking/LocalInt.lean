module
public import PlanarPacking.LocalLim
public import PlanarPacking.LocalDom

/-!
# Limits of the localized masses
-/
@[expose] public section
namespace PlanarPacking
open Real MeasureTheory Filter Topology

/-- The boundary of the limiting region: `u = P v`. -/
noncomputable def bdry (a s t v : ℝ) : ℝ := max (a * |v|) t - s * v

theorem continuous_bdry (a s t : ℝ) : Continuous (bdry a s t) := by unfold bdry; fun_prop

theorem bdry_lt_iff {a s t v u : ℝ} (ha : 0 ≤ a) :
    bdry a s t v < u ↔ v * (a - s) < u ∧ v * (-a - s) < u ∧ v * (-s) + t < u := by
  have e : a * |v| = max (a * v) (-(a * v)) := by
    rw [← abs_eq_max_neg, abs_mul, abs_of_nonneg ha]
  unfold bdry
  rw [e, sub_lt_iff_lt_add, max_lt_iff, max_lt_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem lt_bdry_iff {a s t v u : ℝ} (ha : 0 ≤ a) :
    u < bdry a s t v ↔ u < v * (a - s) ∨ u < v * (-a - s) ∨ u < v * (-s) + t := by
  have e : a * |v| = max (a * v) (-(a * v)) := by
    rw [← abs_eq_max_neg, abs_mul, abs_of_nonneg ha]
  unfold bdry
  rw [e, lt_sub_iff_add_lt, lt_max_iff, lt_max_iff, or_assoc]
  constructor
  · rintro (h | h | h)
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · rintro (h | h | h)
    · left; linarith
    · right; left; linarith
    · right; right; linarith

theorem integrand_of_mem {β Δ R τ κ : ℝ} {K : Set (ℝ × ℝ)} {ω v u : ℝ}
    (h1 : edgePt R τ κ (ω / (β * Δ)) ∈ K) (h2 : locPt β Δ R v u ∈ K) :
    integrand β Δ R τ κ K (ω, v, u) = ker β (edgePt R τ κ (ω / (β * Δ))) (locPt β Δ R v u) :=
  Set.indicator_of_mem (s := {p : ℝ × ℝ × ℝ | edgePt R τ κ (p.1 / (β * Δ)) ∈ K ∧
    locPt β Δ R p.2.1 p.2.2 ∈ K}) (a := (ω, v, u)) ⟨h1, h2⟩ _

theorem integrand_of_not {β Δ R τ κ : ℝ} {K : Set (ℝ × ℝ)} {ω v u : ℝ}
    (h : ¬ (edgePt R τ κ (ω / (β * Δ)) ∈ K ∧ locPt β Δ R v u ∈ K)) :
    integrand β Δ R τ κ K (ω, v, u) = 0 :=
  Set.indicator_of_notMem (s := {p : ℝ × ℝ × ℝ | edgePt R τ κ (p.1 / (β * Δ)) ∈ K ∧
    locPt β Δ R p.2.1 p.2.2 ∈ K}) (a := (ω, v, u)) h _

/-- The mass of the limiting region of the body. -/
noncomputable def bodyInt (a s t : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | bdry a s t p.1 < p.2} (fun p => exp (-p.2 / 2)) p

namespace Frames
variable {B a : ℝ} {β Δ b s t : ℕ → ℝ} {b₀ s₀ t₀ : ℝ} {K : ℕ → Set (ℝ × ℝ)}
  (F : Frames B a β Δ b s t b₀ s₀ t₀ K)
include F

theorem ha : 0 < a := by have := (F.adm 0).ha; linarith

theorem ht₀ : 0 ≤ t₀ := ge_of_tendsto' F.ht fun n => (F.adm n).ht

theorem mem_iff' {A V : ℕ → ℝ} {A₀ V₀ : ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hV : Tendsto V atTop (𝓝 V₀)) :
    ∀ᶠ n in atTop, ((1 + b n / β n - A n / β n, V n / (β n * Δ n)) ∈ K n ↔
      V n * (sin ((a - s n) * Δ n) / Δ n) ≤ A n * cos ((a - s n) * Δ n) ∧
      V n * (sin ((-a - s n) * Δ n) / Δ n) ≤ A n * cos ((-a - s n) * Δ n) ∧
      V n * (sin (-s n * Δ n) / Δ n) + t n ≤ A n * cos (-s n * Δ n)) := by
  filter_upwards [F.mem_iff hA hV] with n hn
  exact hn.trans (F.own_iff n)

/-- Dominated convergence for one edge of the group. -/
theorem tendsto_gen {τ κ : ℕ → ℝ} {A V : ℝ → ℕ → ℝ} {A₀ V₀ : ℝ → ℝ} {E : Set ℝ}
    (hdom : ∀ n p, integrand (β n) (Δ n) (1 + b n / β n) (τ n) (κ n) (K n) p ≤ major B p)
    (hx : ∀ ω n, edgePt (1 + b n / β n) (τ n) (κ n) (ω / (β n * Δ n)) =
      (1 + b n / β n - A ω n / β n, V ω n / (β n * Δ n)))
    (hA : ∀ ω, Tendsto (A ω) atTop (𝓝 (A₀ ω))) (hV : ∀ ω, Tendsto (V ω) atTop (𝓝 (V₀ ω)))
    (hE : ∀ᵐ ω : ℝ, (ω ∈ E ∧ ∀ᶠ n in atTop,
        edgePt (1 + b n / β n) (τ n) (κ n) (ω / (β n * Δ n)) ∈ K n) ∨
      (ω ∉ E ∧ ∀ᶠ n in atTop,
        edgePt (1 + b n / β n) (τ n) (κ n) (ω / (β n * Δ n)) ∉ K n)) :
    Tendsto (fun n => ∫ p, integrand (β n) (Δ n) (1 + b n / β n) (τ n) (κ n) (K n) p) atTop
      (𝓝 (exp b₀ * ((∫ ω, E.indicator (fun ω => exp (-A₀ ω / 2)) ω) * bodyInt a s₀ t₀))) := by
  have hlim : exp b₀ * ((∫ ω, E.indicator (fun ω => exp (-A₀ ω / 2)) ω) * bodyInt a s₀ t₀) =
      ∫ p : ℝ × ℝ × ℝ, exp b₀ * (E.indicator (fun ω => exp (-A₀ ω / 2)) p.1 *
        Set.indicator {p : ℝ × ℝ | bdry a s₀ t₀ p.1 < p.2} (fun p => exp (-p.2 / 2)) p.2) := by
    rw [integral_const_mul, bodyInt, ← integral_prod_mul]; rfl
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (major B)
    (fun n => (measurable_integrand _ _ _ _ _ (F.hyp n).meas).aestronglyMeasurable)
    (integrable_major B) (fun n => Eventually.of_forall fun p => ?_) ?_
  · rw [norm_of_nonneg (integrand_nonneg _ _ _ _ _ _ _)]; exact hdom n p
  have h1 : ∀ᵐ p : ℝ × ℝ × ℝ, (p.1 ∈ E ∧ ∀ᶠ n in atTop,
        edgePt (1 + b n / β n) (τ n) (κ n) (p.1 / (β n * Δ n)) ∈ K n) ∨
      (p.1 ∉ E ∧ ∀ᶠ n in atTop,
        edgePt (1 + b n / β n) (τ n) (κ n) (p.1 / (β n * Δ n)) ∉ K n) :=
    Measure.quasiMeasurePreserving_fst.ae hE
  have h2 : ∀ᵐ p : ℝ × ℝ × ℝ, bdry a s₀ t₀ p.2.1 ≠ p.2.2 := by
    have h3 : ∀ᵐ q : ℝ × ℝ, bdry a s₀ t₀ q.1 ≠ q.2 := by
      have hm : MeasurableSet {q : ℝ × ℝ | bdry a s₀ t₀ q.1 ≠ q.2} :=
        (measurableSet_eq_fun ((continuous_bdry _ _ _).measurable.comp measurable_fst)
          measurable_snd).compl
      rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
      refine Eventually.of_forall fun v => ?_
      have : ∀ᵐ u : ℝ, u ≠ bdry a s₀ t₀ v := by simp [ae_iff]
      filter_upwards [this] with u hu using hu.symm
    exact Measure.quasiMeasurePreserving_snd.ae h3
  filter_upwards [h1, h2] with p hp1 hp2
  obtain ⟨ω, v, u⟩ := p
  simp only at hp1 hp2
  have hyE : ∀ n, locPt (β n) (Δ n) (1 + b n / β n) v u =
    (1 + b n / β n - (fun _ => u) n / β n, (fun _ => v) n / (β n * Δ n)) := fun n => rfl
  rcases hp1 with ⟨hω, h1⟩ | ⟨hω, h1⟩
  swap
  · rw [Set.indicator_of_notMem hω, zero_mul, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with n hn
    exact (integrand_of_not fun h => hn h.1).symm
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · have h3 := (bdry_lt_iff F.ha.le).1 hlt
    have h4 := F.mem_of_lt (tendsto_const_nhds (x := u)) (tendsto_const_nhds (x := v))
      h3.1 h3.2.1 h3.2.2
    have e : exp b₀ * (E.indicator (fun ω => exp (-A₀ ω / 2)) ω *
        Set.indicator {p : ℝ × ℝ | bdry a s₀ t₀ p.1 < p.2} (fun p => exp (-p.2 / 2)) (v, u))
        = exp (b₀ - (A₀ ω + u) / 2) := by
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show (v, u) ∈ _ from hlt),
        ← exp_add, ← exp_add]
      congr 1; ring
    rw [e]
    refine (F.hker (hA ω) (hV ω) (tendsto_const_nhds (x := u))
      (tendsto_const_nhds (x := v))).congr' ?_
    filter_upwards [h1, h4] with n hn1 hn2
    rw [integrand_of_mem hn1 hn2]
    simp only [hx, hyE]
  · have h3 := (lt_bdry_iff F.ha.le).1 hgt
    have h4 := F.notMem_of_lt (tendsto_const_nhds (x := u)) (tendsto_const_nhds (x := v)) h3
    rw [Set.indicator_of_notMem (show (v, u) ∉ {p : ℝ × ℝ | bdry a s₀ t₀ p.1 < p.2} from
      not_lt.2 hgt.le), mul_zero, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4] with n hn
    exact (integrand_of_not fun h => hn h.2).symm

theorem tendsto_right :
    Tendsto (fun n => ∫ p, integrand (β n) (Δ n) (1 + b n / β n) 0 ((a - s n) * Δ n) (K n) p) atTop
      (𝓝 (exp b₀ * ((∫ ω, (Set.Ioi (t₀ / a)).indicator (fun ω => exp (-(ω * (a - s₀)) / 2)) ω) *
        bodyInt a s₀ t₀))) := by
  have c1 : Tendsto (fun n => a - s n) atTop (𝓝 (a - s₀)) := F.hs.const_sub a
  have ha := F.ha
  have hA : ∀ ω, Tendsto (fun n => ω * (sin ((a - s n) * Δ n) / Δ n)) atTop (𝓝 (ω * (a - s₀))) :=
    fun ω => (F.hsin c1).const_mul ω
  have hV : ∀ ω, Tendsto (fun n => ω * cos ((a - s n) * Δ n)) atTop (𝓝 ω) := fun ω => by
    simpa using (F.hcos c1).const_mul ω
  have hx : ∀ ω n, edgePt (1 + b n / β n) 0 ((a - s n) * Δ n) (ω / (β n * Δ n)) =
      (1 + b n / β n - ω * (sin ((a - s n) * Δ n) / Δ n) / β n,
        ω * cos ((a - s n) * Δ n) / (β n * Δ n)) := by
    intro ω n
    have h1 := (F.adm n).pos.ne'
    have h2 := (F.adm n).hΔ.ne'
    simp only [edgePt]
    ext <;> simp <;> field_simp
  refine F.tendsto_gen (fun n p => dom_right (F.adm n) (F.hyp n) p) hx hA hV ?_
  have hne : ∀ᵐ ω : ℝ, ω ≠ t₀ / a := by simp [ae_iff]
  filter_upwards [hne] with ω hω
  simp only [hx]
  rcases lt_or_gt_of_ne hω with h | h
  · right
    refine ⟨not_lt.2 h.le, F.notMem_of_lt (hA ω) (hV ω) (Or.inr (Or.inr ?_))⟩
    rw [lt_div_iff₀ ha] at h
    linarith
  · left
    refine ⟨h, ?_⟩
    have h0 : 0 < ω := lt_of_le_of_lt (div_nonneg F.ht₀ ha.le) h
    rw [div_lt_iff₀ ha] at h
    have c2 : Tendsto (fun n => -a - s n) atTop (𝓝 (-a - s₀)) := F.hs.const_sub (-a)
    have c3 := F.hs.neg
    have l2 := ((hV ω).mul (F.hsin c2)).eventually_lt ((hA ω).mul (F.hcos c2)) (by nlinarith)
    have l3 := (((hV ω).mul (F.hsin c3)).add F.ht).eventually_lt ((hA ω).mul (F.hcos c3))
      (by linarith)
    filter_upwards [F.mem_iff' (hA ω) (hV ω), l2, l3] with n hn a2 a3
    exact hn.2 ⟨le_of_eq (by ring), a2.le, a3.le⟩

theorem tendsto_central :
    Tendsto (fun n => ∫ p, integrand (β n) (Δ n) (1 + b n / β n) (t n / β n) (-s n * Δ n) (K n) p)
      atTop (𝓝 (exp b₀ * ((∫ ω, (Set.Ioo (-(t₀ / a)) (t₀ / a)).indicator
        (fun ω => exp (-(t₀ + ω * (-s₀)) / 2)) ω) * bodyInt a s₀ t₀))) := by
  have ha := F.ha
  have c3 := F.hs.neg
  have hA : ∀ ω, Tendsto (fun n => t n * cos (-s n * Δ n) + ω * (sin (-s n * Δ n) / Δ n)) atTop
      (𝓝 (t₀ + ω * (-s₀))) := fun ω => by
    simpa using (F.ht.mul (F.hcos c3)).add ((F.hsin c3).const_mul ω)
  have hV : ∀ ω, Tendsto (fun n => -(t n * (Δ n * (Δ n * (sin (-s n * Δ n) / Δ n)))) +
      ω * cos (-s n * Δ n)) atTop (𝓝 ω) := fun ω => by
    simpa using (F.ht.mul (F.hΔ.mul (F.hΔ.mul (F.hsin c3)))).neg.add ((F.hcos c3).const_mul ω)
  have hx : ∀ ω n, edgePt (1 + b n / β n) (t n / β n) (-s n * Δ n) (ω / (β n * Δ n)) =
      (1 + b n / β n - (t n * cos (-s n * Δ n) + ω * (sin (-s n * Δ n) / Δ n)) / β n,
        (-(t n * (Δ n * (Δ n * (sin (-s n * Δ n) / Δ n)))) + ω * cos (-s n * Δ n)) /
          (β n * Δ n)) := by
    intro ω n
    have h1 := (F.adm n).pos.ne'
    have h2 := (F.adm n).hΔ.ne'
    simp only [edgePt]
    ext
    · simp only; field_simp; ring
    · simp only; field_simp
  refine F.tendsto_gen (fun n p => dom_central (F.adm n) (F.hyp n) p) hx hA hV ?_
  have hne : ∀ᵐ ω : ℝ, ω ≠ t₀ / a := by simp [ae_iff]
  have hne' : ∀ᵐ ω : ℝ, ω ≠ -(t₀ / a) := by simp [ae_iff]
  filter_upwards [hne, hne'] with ω hω hω'
  simp only [hx]
  rcases lt_or_gt_of_ne hω with h | h
  swap
  · right
    refine ⟨fun hh => not_lt.2 h.le hh.2, F.notMem_of_lt (hA ω) (hV ω) (Or.inl ?_)⟩
    rw [div_lt_iff₀ ha] at h
    linarith
  rcases lt_or_gt_of_ne hω' with h' | h'
  · right
    refine ⟨fun hh => not_lt.2 h'.le hh.1, F.notMem_of_lt (hA ω) (hV ω) (Or.inr (Or.inl ?_))⟩
    rw [lt_neg, div_lt_iff₀ ha] at h'
    linarith
  · left
    refine ⟨⟨h', h⟩, ?_⟩
    rw [neg_lt, lt_div_iff₀ ha] at h'
    rw [lt_div_iff₀ ha] at h
    have c1 : Tendsto (fun n => a - s n) atTop (𝓝 (a - s₀)) := F.hs.const_sub a
    have c2 : Tendsto (fun n => -a - s n) atTop (𝓝 (-a - s₀)) := F.hs.const_sub (-a)
    have l1 := ((hV ω).mul (F.hsin c1)).eventually_lt ((hA ω).mul (F.hcos c1)) (by linarith)
    have l2 := ((hV ω).mul (F.hsin c2)).eventually_lt ((hA ω).mul (F.hcos c2)) (by linarith)
    filter_upwards [F.mem_iff' (hA ω) (hV ω), l1, l2] with n hn a1 a2
    refine hn.2 ⟨a1.le, a2.le, le_of_eq ?_⟩
    have h2 := (F.adm n).hΔ.ne'
    have h3 := sin_sq_add_cos_sq (-s n * Δ n)
    generalize sin (-s n * Δ n) = S at h3 ⊢
    generalize cos (-s n * Δ n) = C at h3 ⊢
    field_simp
    linear_combination (- t n * Δ n) * h3
end Frames
end PlanarPacking
