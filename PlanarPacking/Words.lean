module
public import Mathlib

/-!
# Block words, group centres and the number of separated words

A word `w : Fin m → Bool` cuts the `8 m` consecutive normals of a half-circle into groups: the
block `false` is cut as `2 + 3 + 3` and the block `true` as `3 + 2 + 3`.  Centres of groups are
recorded in half steps, modulo `16 m` (one half-circle).  A dihedral motion of the half-step
lattice which carries the centres of `w` onto the centres of `w'` leaves at most `32 m`
possibilities for `w'`, so at least `2 ^ m / (32 m)` words are pairwise inequivalent.
-/
@[expose] public section
namespace PlanarPacking

/-- Number of normals in each of the three groups of a block. -/
def groupSize : Bool → Fin 3 → ℕ
  | false => ![2, 3, 3]
  | true => ![3, 2, 3]

/-- Position, inside its block, of the first normal of each group. -/
def groupStart : Bool → Fin 3 → ℕ
  | false => ![0, 2, 5]
  | true => ![0, 3, 5]

/-- Twice the position of the centre of each group inside its block. -/
def centreOff : Bool → Fin 3 → ℕ
  | false => ![1, 6, 12]
  | true => ![2, 7, 12]

theorem centreOff_eq (b : Bool) (i : Fin 3) :
    centreOff b i = 2 * groupStart b i + (groupSize b i - 1) := by
  revert b i; decide

theorem centreOff_lt (b : Bool) (i : Fin 3) : centreOff b i < 16 := by
  revert b i; decide

theorem centreOff_eq_one (b : Bool) (i : Fin 3) : centreOff b i = 1 ↔ b = false ∧ i = 0 := by
  revert b i; decide

/-- The half-step position of the centre of the group `(k, i)` of the word `w`. -/
def centre {m : ℕ} (w : Fin m → Bool) (g : Fin m × Fin 3) : ℕ :=
  16 * g.1 + centreOff (w g.1) g.2

theorem centre_lt {m : ℕ} (w : Fin m → Bool) (g : Fin m × Fin 3) : centre w g < 16 * m := by
  have := centreOff_lt (w g.1) g.2
  have := g.1.2
  simp only [centre]; omega

/-- The set of centres modulo one half-circle. -/
def centres {m : ℕ} (w : Fin m → Bool) : Finset (ZMod (16 * m)) :=
  Finset.univ.image fun g => ((centre w g : ℕ) : ZMod (16 * m))

/-- The word can be read off from the centres. -/
theorem eq_false_iff {m : ℕ} (w : Fin m → Bool) (k : Fin m) :
    w k = false ↔ ((16 * (k : ℕ) + 1 : ℕ) : ZMod (16 * m)) ∈ centres w := by
  have hk := k.2
  constructor
  · intro h
    refine Finset.mem_image.2 ⟨(k, 0), Finset.mem_univ _, ?_⟩
    simp [centre, centreOff, h]
  · intro h
    obtain ⟨⟨k', i⟩, -, h⟩ := Finset.mem_image.1 h
    have h1 := centre_lt w (k', i)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h
    simp only [centre] at h
    have h2 := centreOff_lt (w k') i
    have h3 : k' = k := by ext; omega
    subst h3
    have h4 : centreOff (w k') i = 1 := by omega
    exact ((centreOff_eq_one _ _).1 h4).1

theorem centres_injective {m : ℕ} : Function.Injective (centres (m := m)) := by
  intro v w h
  funext k
  have h1 := eq_false_iff v k
  rw [h, ← eq_false_iff w k] at h1
  cases hv : v k <;> cases hw : w k <;> simp_all

/-- Two words are related when a rotation or a reflection of the half-step lattice carries the
centres of the first one onto the centres of the second one. -/
def Congruent {m : ℕ} (v w : Fin m → Bool) : Prop :=
  ∃ (e : ℤˣ) (l : ZMod (16 * m)), centres w = (centres v).image fun c => e • c + l

theorem Congruent.symm {m : ℕ} {v w : Fin m → Bool} (h : Congruent v w) : Congruent w v := by
  obtain ⟨e, l, h⟩ := h
  refine ⟨e, -(e • l), ?_⟩
  rw [h, Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := centres v)]
  refine Finset.image_congr fun c _ => ?_
  simp [smul_add, smul_smul]

/-- A congruence class of words has at most `32 m` elements. -/
theorem card_congruent_le {m : ℕ} (hm : 0 < m) (v : Fin m → Bool) [DecidablePred (Congruent v)] :
    (Finset.univ.filter (Congruent v)).card ≤ 32 * m := by
  have : NeZero (16 * m) := ⟨by omega⟩
  let T : Finset (Finset (ZMod (16 * m))) :=
    (Finset.univ : Finset (ℤˣ × ZMod (16 * m))).image
      fun p => (centres v).image fun c => p.1 • c + p.2
  have h1 : ((Finset.univ.filter (Congruent v)).image centres) ⊆ T := by
    intro D hD
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨e, l, h⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_image.2 ⟨(e, l), Finset.mem_univ _, h.symm⟩
  calc (Finset.univ.filter (Congruent v)).card
      = ((Finset.univ.filter (Congruent v)).image centres).card :=
        (Finset.card_image_of_injective _ centres_injective).symm
    _ ≤ T.card := Finset.card_le_card h1
    _ ≤ (Finset.univ : Finset (ℤˣ × ZMod (16 * m))).card := Finset.card_image_le
    _ = 32 * m := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; simp; ring

/-- There are at least `2 ^ m / (32 m)` pairwise incongruent words. -/
theorem exists_incongruent_words {m : ℕ} (hm : 0 < m) :
    ∃ S : Finset (Fin m → Bool), (∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ Congruent v w) ∧
      2 ^ m ≤ S.card * (32 * m) := by
  classical
  let P : Finset (Finset (Fin m → Bool)) :=
    Finset.univ.filter fun S => ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ Congruent v w
  obtain ⟨S, hS, hmax⟩ := P.exists_max_image Finset.card ⟨∅, by simp [P]⟩
  have hS' := (Finset.mem_filter.1 hS).2
  refine ⟨S, hS', ?_⟩
  have hcov : (Finset.univ : Finset (Fin m → Bool)) ⊆
      S.biUnion fun v => Finset.univ.filter (Congruent v) := by
    intro w _
    by_contra hw
    have hw' : ∀ v ∈ S, ¬ Congruent v w := by simpa using hw
    have hwS : w ∉ S := fun h => hw' w h ⟨1, 0, by simp⟩
    have := hmax (insert w S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact fun h => hw' b hb (ha ▸ h.symm)
      · exact hb ▸ hw' a ha
      · exact hS' a ha b hb hab⟩)
    rw [Finset.card_insert_of_notMem hwS] at this
    omega
  calc 2 ^ m = (Finset.univ : Finset (Fin m → Bool)).card := by simp
    _ ≤ _ := Finset.card_le_card hcov
    _ ≤ S.card * (32 * m) := Finset.card_biUnion_le_card_mul _ _ _ fun v _ => card_congruent_le hm v

end PlanarPacking
