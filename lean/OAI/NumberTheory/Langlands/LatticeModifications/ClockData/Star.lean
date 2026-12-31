module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star.StarDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Bracket

/-!
# Properties of stars

Naming, barycenter length and explicit lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} {c : ClockData Leg} {t : c.Color}

namespace Star

variable (s : c.Star)

@[simp] lemma idx_name (k) : s.idx (s.name k) = k := by
  let h : ∃ a, s.name a = s.name k := ⟨k, rfl⟩
  rw [idx, dite_eq_left h]
  exact s.name.injective h.choose_spec

@[simp] lemma color_none (t) : s.color t none = t := rfl

@[simp] lemma color_some (t j) : s.color t (some j) = c.neighbor t s.δ j := rfl

@[simp] lemma nameColor_name (t k) : s.nameColor t (s.name k) = s.color t k := by
  rw [nameColor, idx_name]

@[simp] lemma nameColor_hub (t) : s.nameColor t s.hub = t := s.nameColor_name t none

lemma rat_color (ht : c.RatLen t) : ∀ k, c.RatLen (s.color t k)
  | none => ht
  | some _ => ht.neighbor s.pos.le _

lemma color_shift (t r k) : s.color (c.shift r t) k = c.shift r (s.color t k) := by
  cases k
  · rfl
  · exact c.neighbor_shift ..

lemma nameColor_shift (t r n) : s.nameColor (c.shift r t) n = c.shift r (s.nameColor t n) :=
  s.color_shift ..

lemma continuous_color (k) : Continuous (fun t => s.color t k) := by
  cases k
  · exact continuous_id
  · apply continuous_pi; intro j
    exact (continuous_apply j).add continuous_const

variable [Fintype Leg]

lemma mem_names {n} : n ∈ s.names ↔ ∃ k, s.name k = n := by simp [names]

@[simp] lemma name_mem (k) : s.name k ∈ s.names := s.mem_names.mpr ⟨k, rfl⟩

@[simp] lemma hub_mem : s.hub ∈ s.names := s.name_mem none

lemma name_idx {n} (hn : n ∈ s.names) : s.name (s.idx n) = n := by
  obtain ⟨_, rfl⟩ := s.mem_names.mp hn
  rw [idx_name]

lemma bracket (t) : c.Bracket (s.nameColor t) s.names t :=
  ⟨s.δ, s.pos, fun j => ⟨s.name (some j), s.name_mem _, s.nameColor_name ..⟩⟩

lemma scale_pos : 0 < s.scale := add_pos (by positivity) s.pos

lemma polar_eq (t) (x : Option c.Jump → ℝ) (j) :
    c.polar (s.color t) x j = (∑ k, x k) * c.len t j + x (some j) * s.δ * c.len t j := by
  rw [polar_apply, Fintype.sum_option, color_none]
  simp only [color_some, len_neighbor _ s.pos.le, mul_add, mul_one, mul_ite, mul_zero,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_option]
  ring

lemma polar_one (t j) : c.polar (s.color t) 1 j = s.scale * c.len t j := by
  simp [polar_eq, scale, add_mul]

lemma mem_face {i} {a : Supply.Col} : a ∈ s.face i ↔ a.1 = i ∧ a.2 ∈ s.names := by
  obtain ⟨j, n⟩ := a
  simp [face, eq_comm, and_comm]

@[simp] lemma name_mem_face (i k) : (i, s.name k) ∈ s.face i := s.mem_face.mpr ⟨rfl, s.name_mem k⟩

@[simp] lemma hub_mem_face (i) : (i, s.hub) ∈ s.face i := s.name_mem_face i none

lemma face_nonempty (i) : (s.face i).Nonempty := ⟨_, s.hub_mem_face i⟩

@[simp] lemma slots_face (i) : (s.face i).slots = {i} := by
  ext j
  rw [Supply.Face.slots, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact (s.mem_face.mp ha).1
  · rintro rfl; exact ⟨_, s.hub_mem_face j, rfl⟩

@[simp] lemma card_names : s.names.card = Fintype.card c.Jump + 1 := by simp [names]

@[simp] lemma card_face (i) : (s.face i).card = Fintype.card c.Jump + 1 := by
  rw [face, Finset.card_image_of_injective, card_names]
  exact fun _ _ h => (Prod.mk.inj h).2

/-- Label choice with fresh names. -/
theorem exists_name (avoid : Finset ℕ) :
    ∃ name : Option c.Jump ↪ ℕ, ∀ k, name k ∉ avoid := by
  let f := Fintype.equivFin (Option c.Jump)
  let m := avoid.sup id
  refine ⟨⟨fun k => m + ((f k).val + 1), ?_⟩, ?_⟩
  · intro a b h
    exact f.injective (Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel h)))
  · intro k h
    have : m + ((f k).val + 1) ≤ m := Finset.le_sup (f := id) h
    omega

theorem exists_fresh (avoid : Finset ℕ) {δ : ℚ} (hδ : 0 < δ) :
    ∃ s : c.Star, s.δ = δ ∧ Disjoint s.names avoid := by
  obtain ⟨name, hn⟩ := exists_name (c := c) avoid
  let s : c.Star := ⟨δ, hδ, name⟩
  refine ⟨s, rfl, Finset.disjoint_left.mpr fun n h => ?_⟩
  obtain ⟨k, rfl⟩ := s.mem_names.mp h
  exact hn k

open Filter Topology

/-- A common small step works on a compact set of centers. -/
theorem eventually_color {K : Set c.Color} (hk : IsCompact K) {P : c.Color → c.Color → Prop}
    (h : ∀ t ∈ K, ∀ᶠ p : c.Color × c.Color in 𝓝 (t, t), P p.1 p.2) :
    ∀ᶠ δ : ℚ in 𝓝[>] 0, ∀ s : c.Star, s.δ = δ → ∀ t ∈ K, ∀ a, P t (s.color t a) := by
  have h₁ : ∀ᶠ δ : ℚ in 𝓝 0, ∀ j, ∀ t ∈ K, P t (c.neighbor t δ j) := by
    rw [eventually_all]
    intro j
    let N : Set (ℚ × c.Color) := {p | P p.2 (c.neighbor p.2 p.1 j)}
    have hi : {(0 : ℚ)} ×ˢ K ⊆ interior N := by
      rintro ⟨δ, t⟩ ⟨(rfl : δ = 0), ht⟩
      have htend : Tendsto (fun p : ℚ × c.Color => c.neighbor p.2 p.1 j) (𝓝 (0, t)) (𝓝 t) := by
        have hfunc : (fun p : ℚ × c.Color => c.neighbor p.2 p.1 j) =
            (fun p => p.2 + c.neighbor 0 p.1 j) := by
          funext p k
          rw [Pi.add_apply, neighbor, neighbor, Pi.zero_apply, zero_add]
        rw [hfunc]
        simpa only [add_zero, Function.comp_apply] using
          (continuous_snd.tendsto ((0 : ℚ), t)).add
            ((c.tendsto_neighbor 0 j).comp (continuous_fst.tendsto (0, t)))
      exact mem_interior_iff_mem_nhds.mpr
        (((continuous_snd.tendsto _).prodMk_nhds htend) (h t ht))
    obtain ⟨u, v, hu, _, h0, hv, hh⟩ :=
      generalized_tube_lemma isCompact_singleton hk isOpen_interior hi
    filter_upwards [hu.mem_nhds (h0 rfl)] with δ hδ t ht
    change (δ, t) ∈ N
    exact interior_subset (hh (show (δ, t) ∈ _ from ⟨hδ, hv ht⟩))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds] with δ hδ
  rintro r rfl t ht (_ | j)
  · exact (h t ht).self_of_nhds
  · exact hδ j t ht

/-- Explicit signed correction giving a prescribed *relative* change in lengths. -/
def correction (v : c.Jump → ℝ) : Option c.Jump → ℝ
  | none => -∑ j, v j / s.δ
  | some j => v j / s.δ

lemma polar_correction (t v j) :
    c.polar (s.color t) (s.correction v) j = v j * c.len t j := by
  have hp : (0 : ℝ) < s.δ := by exact_mod_cast s.pos
  rw [polar_eq, Fintype.sum_option]
  simp only [correction, neg_add_cancel, zero_mul, div_mul_cancel₀ _ hp.ne', zero_add]

end Star

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
