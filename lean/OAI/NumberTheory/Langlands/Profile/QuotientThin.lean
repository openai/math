module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Profile.Thin
import OAI.NumberTheory.Langlands.TimeGroup.Skew

/-!
# Splitting a coarse-thin profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile


open Filter Topology _root_.MeasureTheory TimeGroup

variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalGroup H] [T2Space H]

open Function Set

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [BorelSpace G] [Group G] in
private lemma cover_induction (P : Profile G → Prop)
    (add : ∀ f g, f ⊓ g = 0 → P f → P g → P (f ⊔ g)) (zero : P 0)
    {c : ℝ} {ι : Type} (W : ι → Set (TimeGroup G)) (hm : ∀ i, MeasurableSet (W i))
    (base : ∀ f : Profile G, (∀ x, f x ≤ c) → ∀ i, support f ⊆ W i → P f)
    (s : Finset ι) (f : Profile G) (hf : ∀ x, f x ≤ c)
    (h : ∀ x ∈ support f, ∃ i ∈ s, x ∈ W i) :
    P f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have : f = 0 := by
      ext x
      exact not_not.mp (by simpa using h x)
    simpa [this]
  | @insert i s _ ih =>
    let a := f.restrict (hm i)
    let b := f.restrict (hm i).compl
    have e : f = a ⊔ b := by
      ext x
      by_cases hx : x ∈ W i <;> simp [a,b,hx]
    have ha (x) := (show a ≤ f by rw [e]; exact le_sup_left) x
    have hb (x) := (show b ≤ f by rw [e]; exact le_sup_right) x
    rw [e]
    apply add
    · ext x
      by_cases hx : x ∈ W i <;> simp [a,b,hx]
    · exact base a (fun x => (ha x).trans (hf x)) i (fun x hx =>
        not_not.mp fun e => hx (by simp [a,e]))
    · apply ih b (fun x => (hb x).trans (hf x))
      intro x hx
      have : x ∉ W i := fun e => hx (by simp [b,e])
      obtain ⟨j,hj,hx⟩ := h x (by simpa [b,this] using hx)
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),hx⟩

/-- A principle to prove assertions for sufficiently thin quotient profiles by
splitting their lift into disjoint sufficiently thin profiles about exact centers
in the fiber. -/
theorem eventually_pull_thin (φ : G →ₜ* H) (hφ : Surjective φ)
    {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ f in thin H, ∀ z : TimeGroup H, ∀ P : Profile G → Prop,
      (∀ g g', g ⊓ g' = 0 → P g → P g' → P (g ⊔ g')) →
      (∀ g y, TimeGroup.map φ y = z → Thin g U c y → P g) →
      P ((f.right z).pull φ) := by
  let Q := TimeGroup.map φ
  let K := (Q ⁻¹' {1})
  have hp : IsProperMap Q := (TimePreserving.map _).isProperMap
  have hK : IsCompact K := hp.isCompact_preimage isCompact_singleton
  let W (y : K) := {x | x * y.val⁻¹ ∈ interior U}
  have ho (y) : IsOpen (W y) := isOpen_interior.preimage (continuous_id.mul continuous_const)
  obtain ⟨s, hcov⟩ := hK.elim_finite_subcover W ho (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, show x*x⁻¹ ∈ interior U by simpa using mem_interior_iff_mem_nhds.mpr hU⟩)
  let E := ⋃ y ∈ s, W y
  have hE : IsOpen E := isOpen_iUnion fun _ => isOpen_iUnion fun _ => ho _
  have hcE : (Q '' Eᶜ)ᶜ ∈ 𝓝 1 := by
    apply (hp.isClosedMap _ hE.isClosed_compl).isOpen_compl.mem_nhds
    rintro ⟨x,hx,e⟩
    exact hx (hcov e)
  filter_upwards [eventually_thin_mem hcE hc] with f hf z P add base
  have hQ : Surjective Q := (TimePreserving.map _).surjective hφ
  obtain ⟨z,rfl⟩ := hQ z
  obtain ⟨hf,hc'⟩ := thin_one.mp hf
  refine cover_induction P add (base _ z rfl (thin_zero hc.le))
    (fun y => (· * z⁻¹) ⁻¹' W y) (fun y =>
      ((ho y).preimage (continuous_id.mul continuous_const)).measurableSet)
    ?_ s _ (fun _ => hc' _) ?_
  · intro g hg y hgy
    refine base g (y * z) ?_ ⟨?_,hg⟩
    · have e : Q y.val = 1 := y.property
      change Q _ = _
      rw [map_mul,e,one_mul]
    · intro x hx
      have e : (x * z⁻¹) * y.val⁻¹ ∈ interior U := hgy hx
      change x * _ ∈ U
      rw [mul_inv_rev, ← mul_assoc]
      exact interior_subset e
  · intro x hx
    have he : Q (x * z⁻¹) ∈ support f := by rw [map_mul,map_inv]; exact hx
    have hk : x * z⁻¹ ∈ E := not_not.mp (fun h => hf he ⟨_,h,rfl⟩)
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hk
    exact ⟨i,hi,h⟩

end OAI.NumberTheory.Langlands.Profile
