module
public import PlanarPacking.Mass
public import PlanarPacking.Root

/-!
# Uniform convergence of the edge masses
-/
@[expose] public section
namespace PlanarPacking
open MeasureTheory Measure Set Filter Topology Real

theorem Psi_neg (z : ℝ) : Psi (-z) = Psi z := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun x => exp (z * x))
  simp only [neg_neg] at h
  rw [Psi, Psi, ← h]
  congr 1; funext x; congr 1; ring

theorem Zfac_neg (a s t : ℝ) : Zfac a (-s) t = Zfac a s t := by
  have : Lc a (-s) t = Lc a s t := by
    rw [Lc, Lc, show -s * t / (2 * a) = -(s * t / (2 * a)) by ring, Psi_neg]
  rw [Zfac, Zfac, this, neg_neg]; ring

theorem continuous_Psi : Continuous Psi := by
  unfold Psi
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

theorem tendsto_Lr {a : ℝ} {s t : ℕ → ℝ} {s₀ t₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝 t₀)) (h : a - s₀ ≠ 0) :
    Tendsto (fun n => Lr a (s n) (t n)) atTop (𝓝 (Lr a s₀ t₀)) := by
  unfold Lr
  have h1 := hs.const_sub a
  exact ((tendsto_const_nhds).div h1 h).mul
    ((continuous_exp.tendsto _).comp ((h1.mul ht).neg.div_const _))

theorem tendsto_Lc {a : ℝ} {s t : ℕ → ℝ} {s₀ t₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => Lc a (s n) (t n)) atTop (𝓝 (Lc a s₀ t₀)) := by
  unfold Lc
  exact (((continuous_exp.tendsto _).comp (ht.neg.div_const _)).mul (ht.div_const _)).mul
    ((continuous_Psi.tendsto _).comp ((hs.mul ht).div_const _))

theorem tendsto_limitMass {κ : Bool} {x : ℕ → Fin 3 → ℝ} {b₀ s₀ t₀ : ℝ}
    (hb : Tendsto (fun n => x n 0) atTop (𝓝 b₀)) (hs : Tendsto (fun n => x n 1) atTop (𝓝 s₀))
    (ht : Tendsto (fun n => cut κ (x n 2)) atTop (𝓝 t₀)) (h : |s₀| ≤ 1 / 200) (c : Fin 3)
    (hc : c = 1 → κ = true) :
    Tendsto (fun n => limitMass κ (x n) c) atTop (𝓝
      (![exp b₀ * (Lr (halfSpan κ) (-s₀) t₀ * Zfac (halfSpan κ) s₀ t₀),
        exp b₀ * (Lc (halfSpan κ) s₀ t₀ * Zfac (halfSpan κ) s₀ t₀),
        exp b₀ * (Lr (halfSpan κ) s₀ t₀ * Zfac (halfSpan κ) s₀ t₀)] c)) := by
  have hb' := (continuous_exp.tendsto _).comp hb
  have ha := halfSpan_cases κ
  have hs' := abs_le.1 h
  have n1 : halfSpan κ - s₀ ≠ 0 := by rcases ha with h | h <;> rw [h] <;> linarith
  have n2 : halfSpan κ - -s₀ ≠ 0 := by rcases ha with h | h <;> rw [h] <;> linarith
  have l1 := tendsto_Lr hs ht n1
  have l2 := tendsto_Lr hs.neg ht n2
  have l3 := tendsto_Lc (a := halfSpan κ) hs ht
  have z : Tendsto (fun n => Zfac (halfSpan κ) (x n 1) (cut κ (x n 2))) atTop
      (𝓝 (Zfac (halfSpan κ) s₀ t₀)) := ((l2.add l3).add l1).const_mul 2
  fin_cases c
  · exact hb'.mul (l2.mul z)
  · obtain rfl := hc rfl
    exact hb'.mul (l3.mul z)
  · exact hb'.mul (l1.mul z)

/-- Convergence of the masses along a sequence. -/
theorem tendsto_mass {B : ℝ} (p : ℝ) {κ : Bool} {β Δ : ℕ → ℝ} {m : ℕ → ℕ} {W : ℕ → ℤ → Bool}
    {X : ℕ → ℤ → Fin 3 → Fin 3 → ℝ} {k : ℕ → ℤ} {i : ℕ → Fin 3} {b₀ s₀ t₀ : ℝ}
    (S : ∀ n, Scale B (β n) (Δ n) (m n) (W n) (X n)) (hκ : ∀ n, kind (W n (k n)) (i n) = κ)
    (hΔ : Tendsto Δ atTop (𝓝 0)) (hM : Tendsto (fun n => β n * Δ n ^ 2) atTop atTop)
    (hb : Tendsto (fun n => X n (k n) (i n) 0) atTop (𝓝 b₀))
    (hs : Tendsto (fun n => X n (k n) (i n) 1) atTop (𝓝 s₀))
    (ht : Tendsto (fun n => cut κ (X n (k n) (i n) 2)) atTop (𝓝 t₀)) (c : Fin 3)
    (hc : c = 1 → κ = true) :
    Tendsto (fun n => mass p (β n) (Δ n) (W n) (X n) (k n) (i n) c) atTop (𝓝
      (![exp b₀ * (Lr (halfSpan κ) (-s₀) t₀ * Zfac (halfSpan κ) s₀ t₀),
        exp b₀ * (Lc (halfSpan κ) s₀ t₀ * Zfac (halfSpan κ) s₀ t₀),
        exp b₀ * (Lr (halfSpan κ) s₀ t₀ * Zfac (halfSpan κ) s₀ t₀)] c)) := by
  have hh : ∀ n, hsp (W n) (k n) (i n) = halfSpan κ := fun n => by rw [hsp, hκ]
  have F : Frames B (halfSpan κ) β Δ (fun n => X n (k n) (i n) 0) (fun n => X n (k n) (i n) 1)
      (fun n => cut κ (X n (k n) (i n) 2)) b₀ s₀ t₀
      (fun n => frameBody (β n) (Δ n) (W n) (X n) (k n) (i n)) := by
    refine ⟨fun n => ?_, fun n => ?_, hΔ, hM, hb, hs, ht⟩
    · have := (S n).adm (k n) (i n)
      rwa [hκ] at this
    · have := (S n).localHyp (k n) (i n)
      rwa [hκ, hh] at this
  have ha : 0 < halfSpan κ := F.ha
  have ht₀ := F.ht₀
  have hs₀ : |s₀| ≤ 1 / 200 := le_of_tendsto' hs.abs fun n => (S n).hs _ _
  have hs₁ : |s₀| < halfSpan κ := lt_of_le_of_lt hs₀ (by
    rcases halfSpan_cases κ with h | h <;> rw [h] <;> norm_num)
  have hs₂ : |-s₀| < halfSpan κ := by rwa [abs_neg]
  have hR : Tendsto (fun n => 1 + X n (k n) (i n) 0 / β n) atTop (𝓝 1) := by
    simpa using (hb.div_atTop F.hβ).const_add 1
  have pw : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 1) →
      Tendsto (fun n => f n ^ (1 - p)) atTop (𝓝 1) := fun hf => by
    simpa using hf.rpow_const (p := 1 - p) (Or.inl one_ne_zero)
  fin_cases c
  · have h1 := F.reflect.tendsto_right
    rw [integral_right ha hs₂, bodyInt_eq ha hs₂ ht₀, Zfac_neg] at h1
    have h2 : Tendsto (fun n => (1 + X n (k n) (i n) 0 / β n) *
        cos ((-halfSpan κ - X n (k n) (i n) 1) * Δ n)) atTop (𝓝 1) := by
      simpa using hR.mul (F.hcos (hs.const_sub (-halfSpan κ)))
    have h3 := (pw h2).mul h1
    rw [one_mul] at h3
    refine h3.congr fun n => ?_
    simp only [mass, hh]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [show (-halfSpan κ - X n (k n) (i n) 1) * Δ n =
      -((halfSpan κ - -X n (k n) (i n) 1) * Δ n) by ring, integral_reflect]
  · obtain rfl := hc rfl
    have h1 := F.tendsto_central
    rw [integral_central ha ht₀, bodyInt_eq ha hs₁ ht₀] at h1
    have h2 : Tendsto (fun n => (1 + X n (k n) (i n) 0 / β n) *
        cos (-X n (k n) (i n) 1 * Δ n) - X n (k n) (i n) 2 / β n) atTop (𝓝 1) := by
      simpa [cut] using (hR.mul (F.hcos hs.neg)).sub (F.ht.div_atTop F.hβ)
    have h3 := (pw h2).mul h1
    rw [one_mul] at h3
    refine h3.congr fun n => ?_
    simp [mass, hκ, cut]
  · have h1 := F.tendsto_right
    rw [integral_right ha hs₁, bodyInt_eq ha hs₁ ht₀] at h1
    have h2 : Tendsto (fun n => (1 + X n (k n) (i n) 0 / β n) *
        cos ((halfSpan κ - X n (k n) (i n) 1) * Δ n)) atTop (𝓝 1) := by
      simpa using hR.mul (F.hcos (hs.const_sub (halfSpan κ)))
    have h3 := (pw h2).mul h1
    rw [one_mul] at h3
    refine h3.congr fun n => ?_
    simp [mass, hh]

/-- The masses are uniformly close to the limiting masses. -/
theorem uniform_mass_aux (p B : ℝ) (κ : Bool) (c : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (β Δ : ℝ) (m : ℕ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ),
      Scale B β Δ m W X → N ≤ β * Δ ^ 2 → Δ ≤ 1 / (N + 1) → ∀ k i, kind (W k) i = κ →
      |mass p β Δ W X k i c - limitMass κ (X k i) c| ≤ ε := by
  by_cases hc : c = 1 → κ = true
  swap
  · push Not at hc
    obtain ⟨rfl, h⟩ := hc
    have hκ : κ = false := by simpa using h
    subst hκ
    refine ⟨0, fun β Δ m W X _ _ _ k i hk => ?_⟩
    simp [mass, limitMass, hk, hε.le]
  by_contra hcon
  push Not at hcon
  choose β Δ m W X S h1 h2 k i hk h3 using hcon
  set z : ℕ → ℝ × ℝ × ℝ := fun n =>
    (X n (k n) (i n) 0, X n (k n) (i n) 1, cut κ (X n (k n) (i n) 2)) with hz
  have hcpt : IsCompact (Icc (-B) B ×ˢ Icc (-(1 / 200) : ℝ) (1 / 200) ×ˢ Icc (0 : ℝ) 2) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem : ∀ n, z n ∈ Icc (-B) B ×ˢ Icc (-(1 / 200) : ℝ) (1 / 200) ×ˢ Icc (0 : ℝ) 2 := by
    intro n
    have A := (S n).adm (k n) (i n)
    rw [hk] at A
    exact ⟨abs_le.1 A.hb, abs_le.1 A.hs, A.ht, A.ht2⟩
  obtain ⟨⟨b₀, s₀, t₀⟩, hz₀, φ, hφ, hlim⟩ := hcpt.tendsto_subseq hmem
  have hb : Tendsto (fun n => X (φ n) (k (φ n)) (i (φ n)) 0) atTop (𝓝 b₀) :=
    (continuous_fst.tendsto _).comp hlim
  have hs : Tendsto (fun n => X (φ n) (k (φ n)) (i (φ n)) 1) atTop (𝓝 s₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have ht : Tendsto (fun n => cut κ (X (φ n) (k (φ n)) (i (φ n)) 2)) atTop (𝓝 t₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hΔ : Tendsto Δ atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).Δpos.le) h2 tendsto_one_div_add_atTop_nhds_zero_nat
  have hM : Tendsto (fun n => β n * Δ n ^ 2) atTop atTop :=
    tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop
  have l1 := tendsto_mass p (fun n => S (φ n)) (fun n => hk (φ n)) (hΔ.comp hφ.tendsto_atTop)
    (hM.comp hφ.tendsto_atTop) hb hs ht c hc
  have l2 := tendsto_limitMass hb hs ht (abs_le.2 hz₀.2.1) c hc
  have l3 := (l1.sub l2).abs
  rw [sub_self, abs_zero] at l3
  obtain ⟨n, hn⟩ := (l3.eventually_lt_const hε).exists
  exact absurd hn (not_lt.2 (h3 (φ n)).le)

theorem uniform_mass (p B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (β Δ : ℝ) (m : ℕ) (W : ℤ → Bool) (X : ℤ → Fin 3 → Fin 3 → ℝ),
      Scale B β Δ m W X → N ≤ β * Δ ^ 2 → Δ ≤ 1 / (N + 1) → ∀ k i c,
      |mass p β Δ W X k i c - limitMass (kind (W k) i) (X k i) c| ≤ ε := by
  choose N hN using fun (x : Bool × Fin 3) => uniform_mass_aux p B x.1 x.2 hε
  refine ⟨∑ x, N x, fun β Δ m W X S h1 h2 k i c => ?_⟩
  have h3 : N (kind (W k) i, c) ≤ ∑ x, N x :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 : (N (kind (W k) i, c) : ℝ) ≤ (∑ x, N x : ℕ) := by exact_mod_cast h3
  exact hN (kind (W k) i, c) β Δ m W X S (h4.trans h1)
    (h2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))) k i rfl

end PlanarPacking
