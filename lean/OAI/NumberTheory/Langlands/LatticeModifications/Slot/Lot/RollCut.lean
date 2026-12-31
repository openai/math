module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tracks
public import OAI.NumberTheory.Langlands.LatticeModifications.Swept
public import OAI.NumberTheory.Langlands.WeaveParts

/-!
# Strumming a lot (cf `Station.Staves`)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open FieldSetup Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

open Lab

namespace Lot
variable (L : Lot S) (R)

abbrev lab := S.chassis.cloth R L.x L.lens.layer L.P L.word

def zoomEquiv : L.A ≃ L.word where
  toFun b := ⟨(b, L.lens.zoom b), Badges.mem_withZoom.mpr ⟨b.2,rfl⟩⟩
  invFun z := ⟨z.1.1, (Badges.mem_withZoom.mp z.2).1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl (Badges.mem_withZoom.mp z.2).2)

abbrev kept (b : L.A) :=
  S.chassis.keptLab R (L.x b) (L.lens.micro b) (L.P.bits b)

def hooks : Parts (L.lab R) (L.kept R) :=
  (Parts.pack _).reindex L.zoomEquiv

def leaves (b : L.A) :
    Parts (L.kept R b)
      (branch (S.chassis.leafLab R (L.x b) (L.lens.micro b)) (L.roll.leaves b)) :=
  Parts.pack _

def staves : Parts (L.lab R) (fun i => (L.Jobs i).lab R) :=
  (L.hooks R).thread (L.leaves R)

variable {R} (D : Vox R p C)
variable {q : l.Quake} (P : Pose q)

private abbrev pitch (i : L.roll.Index) :=
  (L.lens.micro i.1).fee (L.s.score i.1) i.2

private lemma cut_eq :
    L.cut D P = D.weave.weave (L.staves R)
      (fun i => D.leaf (L.x i.1) (L.song P i) (L.pitch i)) := by
  unfold cut Weaver.tuck
  refine (D.weave.weave_reindex _ _ L.zoomEquiv).symm.trans ?_
  exact (D.weave.weave_thread (L.hooks R) (L.leaves R)
    (fun b j => D.leaf (L.x b) (L.song P ⟨b,j⟩) (L.pitch ⟨b,j⟩))).symm

lemma strum_cut :
    strum D L.Jobs (L.staves R) (L.song P) = L.cut D P := by
  rw [strum, cut_eq]
  refine congrArg (D.weave.weave (L.staves R)) (funext fun i => ?_)
  have h : (L.Jobs i).score = L.pitch i := by
    rcases i with ⟨b,j,hj⟩
    cases j <;> rfl
  rw [LeafJob.cut,h]

end Lot
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
