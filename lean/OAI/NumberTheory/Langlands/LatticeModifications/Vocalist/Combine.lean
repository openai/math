module

public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceHarp

/-!
# Parcel splitting

Reconcile merging of two parcel generics by the label weaver with
the generic fibre of the parcel isomorphism. No pressure hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocalist

open CategoryTheory.Langlands

open Mirror Supply
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

private lemma fiber_mul (q : KitRep K (FB C)) (x y) :
    (q.fiber.tensIso x y).hom = (gen C).map (q.tensIso x y).hom :=
  Mor.aid_seq ((gen C).map (q.tensIso x y).hom)

variable {R : RateAtlas K} {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] [VelocityKit.{0}]
  (q : Vocalist R p C) (S : FieldSetup F)
  {A B E : Sigils} (h : CatWords A B E)
  (s : Sb (gen C (q.vox.parcel S A))) (t : Sb (gen C (q.vox.parcel S B)))

def parcelCombine (h : CatWords A B E)
    (s : Sb (gen C (q.vox.parcel S A))) (t : Sb (gen C (q.vox.parcel S B))) :
    Sb (gen C (q.vox.parcel S E)) :=
  q.vox.weave.act (stack.merge _ h) (q.vox.weave.mul s t)

lemma parcelCombine_eq :
    q.parcelCombine S h s t =
      ((gen C).map (q.parcelMerge S h).hom).push (s.tensor t) := by
  let w := S.chassis.brocade R Badge.chip (fun i => zoomMicro i.2) (⊤ : Reserve)
  let x := stack w A
  let y := stack w B
  let m := (q.rep.tensIso x y).hom
  let e := (q.rep.gate (stack.merge w h)).hom
  change ((gen C).map e).push ((q.rep.fiber.tensIso x y).hom.push (s.tensor t)) =
    ((gen C).map (m ≫ₐ e)).push _
  rw [AF.map_seq, Mor.seq_push, fiber_mul]

lemma parcelCombine_out :
    ((gen C).map (q.parcelMerge S h).inv).push (q.parcelCombine S h s t) = s.tensor t := by
  rw [parcelCombine_eq, ← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push]

lemma parcelCombine_into :
    ((gen C).map (q.parcelMerge S h).inv).push (q.parcelCombine S h s t) ≤ s.tensor t :=
  (q.parcelCombine_out S h s t).le

end OAI.NumberTheory.Langlands.LatticeModifications.Vocalist
