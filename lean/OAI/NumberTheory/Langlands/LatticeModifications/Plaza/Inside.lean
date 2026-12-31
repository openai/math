module
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch

/-!
# The interior plaque
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.MeasureTheory
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
local notation "Reg" => Set (Offset S.n k)
local notation "μ" => Offset.Haar S.n k S.b

def inside (Ω : Anchor.Plaque S) : Anchor.Plaque S :=
  ⟨interior (Ω : Reg), {
    measurableSet := isOpen_interior.measurableSet
    null := measure_mono_null frontier_interior_subset Ω.property.null
    compact := Ω.property.compact.of_isClosed_subset isClosed_closure
      (closure_mono interior_subset)
  }⟩

lemma inside_le (Ω : Anchor.Plaque S) : inside Ω ≤ Ω :=
  interior_subset (s := (Ω : Reg))

lemma inside_ae (Ω : Anchor.Plaque S) : (Ω : Reg) =ᵐ[μ] (inside Ω : Reg) := by
  apply ae_iff.mpr
  refine measure_mono_null ?_ Ω.property.null
  intro g hg
  change (g ∈ Ω) ≠ (g ∈ interior (Ω : Reg)) at hg
  have : g ∈ Ω ∧ g ∉ interior (Ω : Reg) :=
    ⟨by
      by_contra hn
      exact hg <| propext ⟨fun h => False.elim (hn h), fun h => interior_subset h⟩,
      fun h => hg <| propext <| iff_of_true (interior_subset h) h⟩
  exact ⟨subset_closure this.1, this.2⟩

lemma reverse_inside [HaveLocale] {q : Nat.Primes} (l : S.Scope q)
    (Ω : Anchor.Plaque S) :
    reverse l (inside Ω) = inside (reverse l Ω) := by
  apply SetLike.coe_injective
  exact (Homeomorph.inv _).preimage_interior (Ω : Reg)

lemma area_sdiff_inside (C : Worth.Patch S) (Ω : Anchor.Plaque S) :
    C.area (Ω \ inside Ω) = 0 := by
  have hm : μ (C.crop (Ω \ inside Ω)) = 0 := by
    refine measure_mono_null ?_ Ω.property.null
    intro g hg
    have hg' : g ∈ Ω \ inside Ω := (C.crop_le _) hg
    exact ⟨subset_closure hg'.1, hg'.2⟩
  rw [Worth.Patch.area, Measure.real, hm]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
