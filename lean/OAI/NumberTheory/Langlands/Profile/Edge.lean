module

public import OAI.NumberTheory.Langlands.Profile.Splits
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Edge filter

For a domain of profiles and a label z, the regime of thin ordered increments near z.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter Topology Function

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

def edge (D : Profile G → Prop) (z : TimeGroup G) : Filter (Profile G × Profile G) where
  sets := {S | ∃ U ∈ 𝓝 z, ∃ η : ℝ, 0 < η ∧ ∀ a b, D a → D b → a ≤ b →
    support (b - a) ⊆ U → (∀ x, (b - a) x ≤ η) → (a, b) ∈ S}
  univ_sets := ⟨_, univ_mem, 1, one_pos, fun _ _ _ _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨U, hU, η, hη, h⟩ hs
    exact ⟨U, hU, η, hη, fun a b ha hb hab hu ht => hs (h a b ha hb hab hu ht)⟩
  inter_sets := by
    rintro _ _ ⟨U, hU, η, hη, h⟩ ⟨V, hV, θ, hθ, h'⟩
    exact ⟨_, inter_mem hU hV, _, lt_min hη hθ, fun a b ha hb hab hu ht =>
      ⟨h a b ha hb hab (hu.trans Set.inter_subset_left) (fun x => (le_min_iff.mp (ht x)).1),
        h' a b ha hb hab (hu.trans Set.inter_subset_right) (fun x => (le_min_iff.mp (ht x)).2)⟩⟩

variable {D : Profile G → Prop} {z : TimeGroup G} {U : Set (TimeGroup G)} {a b : Profile G}

theorem edge_valid (D : Profile G → Prop) (z : TimeGroup G) :
    ∀ᶠ i in edge D z, D i.1 ∧ D i.2 ∧ i.1 ≤ i.2 :=
  ⟨_, univ_mem, _, one_pos, fun _ _ ha hb hab _ _ => ⟨ha, hb, hab⟩⟩

theorem edge_support (D : Profile G → Prop) (hU : U ∈ 𝓝 z) :
    ∀ᶠ i in edge D z, support (i.2 - i.1 : Profile G) ⊆ U :=
  ⟨_, hU, _, one_pos, fun _ _ _ _ _ h _ => h⟩

theorem edge_tsupport [RegularSpace (TimeGroup G)] (D : Profile G → Prop) (hU : U ∈ 𝓝 z) :
    ∀ᶠ i in edge D z, tsupport (i.2 - i.1 : Profile G) ⊆ U := by
  obtain ⟨_, hv, hvc, hu⟩ := exists_mem_nhds_isClosed_subset hU
  exact (edge_support D hv).mono (fun _ h => (closure_minimal h hvc).trans hu)

theorem edge_thin [Group G] [IsTopologicalGroup G] (D : Profile G → Prop)
    (z : TimeGroup G) (hU : U ∈ 𝓝 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in edge D z, Thin (i.2 - i.1) U η z := by
  have h : Tendsto (· * z⁻¹) (𝓝 z) (𝓝 1) := by
    rw [← mul_inv_cancel z]
    exact (continuous_id.mul continuous_const).tendsto z
  exact ⟨_, h hU, _, hη, fun _ _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩⟩

theorem Splits.induction_edge [Nonempty G] (h : Splits D)
    (P : Profile G → Profile G → Prop)
    (trans : ∀ a b c, D a → D b → D c → a ≤ b → b ≤ c → P a b → P b c → P a c)
    (small : ∀ z, ∀ᶠ i in edge D z, P i.1 i.2)
    (ha : D a) (hb : D b) (hab : a ≤ b) : P a b :=
  h.induction P trans small ha hb hab

theorem Splits.induction_edge_on (h : Splits D)
    (ha : D a) (hb : D b) (hab : a ≤ b)
    (P : Profile G → Profile G → Prop)
    (base : P a a)
    (trans : ∀ a b c, D a → D b → D c → a ≤ b → b ≤ c → P a b → P b c → P a c)
    (small : ∀ z ∈ tsupport (b - a), ∀ᶠ i in edge D z, P i.1 i.2) : P a b := by
  refine h.step ha hb hab (P a) base fun z hz => ?_
  obtain ⟨_, hU, _, hη, h⟩ := small z hz
  exact ⟨_, hU, _, hη, fun c d hc hd hac hcd _ hu ht hp =>
    trans a c d ha hc hd hac hcd hp (h c d hc hd hcd hu ht)⟩

end OAI.NumberTheory.Langlands.Profile
