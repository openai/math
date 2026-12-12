module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Result
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsTwist
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-! The jet field and its Galois characterization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix

variable {g : ℕ} {ι : Type} {r : ℕ}

theorem jetCoeffs_injective : Function.Injective (jetCoeffs (g := g) (ι := ι) (r := r)) :=
  fun _ _ h => Matrix.ext fun i j => Jet.ext fun d hd => congrFun h (i,j,⟨d,hd⟩)

theorem regular_jetCoeffs : Regular (jetCoeffs (g := g) (ι := ι) (r := r)) :=
  regular_pi fun _ => (Jet.regular_coeff _).comp (regular_id.matrix_apply ..)

theorem twist_jetCoeffs (σ : GalC) (j : FlagJet g ι r) :
    twist σ (jetCoeffs j) = jetCoeffs (twist σ j) :=
  funext fun _ => (Jet.coeff_twist ..).symm

theorem zInducing_jetCoeffs : ZInducing (jetCoeffs (g := g) (ι := ι) (r := r)) := by
  let cur := fun f (i j : Fin g) (d : Jet.Keys ι r) => (f : _ → ℂ) (i,j,d)
  have h : ZInducing (fun j : FlagJet g ι r => cur (jetCoeffs j)) :=
    zInducing_piMap fun _ => zInducing_piMap fun _ => Jet.zInducing_vec
  exact h.of_factors regular_jetCoeffs (g := cur)
    (regular_pi fun _ => regular_pi fun _ => regular_pi fun _ => regular_apply _) (fun _ => rfl)

theorem jetField_le_iff {j : FlagJet g ι r} {E : IntermediateField qbar ℂ} :
    jetField j ≤ E ↔ IsRationalPoint E j := by
  have : IsRationalPoint E (jetCoeffs j) ↔ IsRationalPoint E j := by
    simp only [IsRationalPoint, twist_jetCoeffs, jetCoeffs_injective.eq_iff]
  rw [← this, isRationalPoint_pi_iff, jetField, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff]
  refine forall_congr' fun i => ?_
  rw [isRationalPoint_iff]
  exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨u,hu⟩; rw [← hu]; exact u.property⟩

theorem jetField_rational (j : FlagJet g ι r) :
    IsRationalPoint (jetField j) j := jetField_le_iff.mp le_rfl

theorem jetField_act {a : Flags.GLFlag g} {j : FlagJet g ι r}
    (ha : IsRationalPoint qbar a) (d : Flags.Admissible a j) :
    jetField (Flags.act a j) = jetField j := by
  apply le_antisymm
  · exact jetField_le_iff.mpr (Flags.rational_act d (ha.mono _) (jetField_rational j))
  · apply jetField_le_iff.mpr
    simpa only [Flags.act_inv d] using
      Flags.rational_act d.inv (ha.inv.mono (jetField (Flags.act a j))) (jetField_rational _)

end OAI.NumberTheory.Transcendence.MixedTate.Jets
