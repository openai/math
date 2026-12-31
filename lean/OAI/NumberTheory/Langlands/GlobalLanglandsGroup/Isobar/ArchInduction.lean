module

public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan

import OAI.NumberTheory.Langlands.ArchGL.Correspondence

/-! Local component of a unitary isobar at an infinite place. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar

open Langlands

variable {F : Type} [Field F] [NumberField F]
  (I : Isobar F) (v : InfinitePlace F)

lemma sum_order {M : Type*} [AddCommMonoid M] (f : TotalCusp F → M)
    (L : List (TotalCusp F)) (h : ↑L = I) :
    ∑ i, f (L.get i) = (I.map f).sum := by
  have e : Finset.univ.val.map L.get = I := by
    rw [Fin.univ_val_map, List.ofFn_get, h]
  rw [← e, Multiset.map_map]
  rfl

/-- Blocks corresponding to an ordering of the constituents. -/
def archBlocks (L : List (TotalCusp F)) (h : ↑L = I) :
    Blocks I.rank (Fin L.length) :=
  ⟨fun i ↦ (L.get i).rank, sum_order I TotalCusp.rank L h⟩

open Langlands.ArchGL

/-- Local archimedean component. Its parameter is the sum of local parameters;
realized by normalized induction (lower parabolic, any order). -/
def hasUniqueArchInduction : Prop :=
  ∃! π : HilbDual (MGL I.rank v.toPlace.Comp),
      π.ArchTempered ∧
      π.archParam = I.params.infinite v ∧
      ∀ (L : List (TotalCusp F)) (h : ↑L = I)
        (τ : ∀ i, HilbRep (MGL (L.get i).rank v.toPlace.Comp)),
        (∀ i, ((L.get i).cusp.loc v).rep.IsIso (τ i)) →
        let σ := (archBlocks I L h).parInd τ
        σ.Unitary ∧ σ.Irred ∧ σ.IsIso π.rep

theorem existsUnique_archInduction (h : Ramanujan F ⊤) :
    I.hasUniqueArchInduction v := by
  have := haveCorrespondence
  let P (p : TotalCusp F) := (p.cusp.loc v).archParam
  have hp (p : TotalCusp F) : (p.cusp.loc v).ArchRec (P p) :=
    ((HilbDual.tempered_arch _).mp
      (h _ le_top p.cusp v)).archRec
  have hr (L : List (TotalCusp F)) (h : ↑L = I)
      (τ : ∀ i, HilbRep (MGL (L.get i).rank v.toPlace.Comp))
      (ht : ∀ i, ((L.get i).cusp.loc v).rep.IsIso (τ i)) :
      ((archBlocks I L h).parInd τ).ArchRec (I.params.infinite v) := by
    change HilbRep.ArchRec _ (I.map P).sum
    rw [← sum_order I P L h]
    exact Correspondence.parInd _ (fun i ↦ (hp _).congr (ht i))
  have hr0 := hr I.toList I.coe_toList _ (fun i ↦ ⟨.refl .., fun _ _ ↦ rfl⟩)
  obtain ⟨hu, hd⟩ := (Correspondence.valid _).mp hr0.valid
  obtain ⟨π, hπ, huniq⟩ := Correspondence.existsUnique _ hu hd
  obtain ⟨ht, hp⟩ := (Correspondence.archRec_iff ..).mp hπ
  refine ⟨π, ⟨ht, hp, ?_⟩, fun π' H ↦ huniq _ <|
    (Correspondence.archRec_iff ..).mpr ⟨H.1, H.2.1⟩⟩
  intro L h τ ht
  have r := hr L h τ ht
  exact ⟨r.unitary, r.irred, r.isIso hπ⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar
