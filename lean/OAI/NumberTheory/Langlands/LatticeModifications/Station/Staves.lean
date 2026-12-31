module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.WeaveParts

/-!
# Flattened presentation of a pose cut

Inner coordinates grouped first by badges, then retained leaves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type*} {K : LabelKit}

open Lab
namespace Station

variable (r : Station I l y) (R : RateAtlas K)
variable (P : Reserve) (A : Badges) (i : I)

abbrev threads :=
  Σ b : A, {j // j ∈ (P.bits b).leaves (r.micro i b)}

def zoomEquiv : A ≃ (r.word A i) where
  toFun b := ⟨(b, (r.lens i).zoom b), Badges.mem_withZoom.mpr ⟨b.2,rfl⟩⟩
  invFun z := ⟨z.1.1, (Badges.mem_withZoom.mp z.2).1⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl (Badges.mem_withZoom.mp z.2).2)

/-- Outer presentation across badges. -/
def hooks :
    Parts (r.lab R P A i)
      (fun b : A => S.chassis.keptLab R (r.x b) (r.micro i b) (P.bits b)) :=
  (Parts.pack _).reindex (r.zoomEquiv A i)

abbrev chipStaves (b : A) :
    Parts (S.chassis.keptLab R (r.x b) (r.micro i b) (P.bits b))
      (branch (S.chassis.leafLab R (r.x b) (r.micro i b))
        ((P.bits b).leaves (r.micro i b))) :=
  Parts.pack _

/-- Flattened coordinates. -/
def staves :
    Parts (r.lab R P A i) (fun t : r.threads P A i =>
      S.chassis.leafLab R (r.x t.1) (r.micro i t.1) t.2) :=
  (r.hooks R P A i).thread (r.chipStaves R P A i)

abbrev joints (X : r.poses A i) (b : A) :=
  X.songs (r.s i) b (Finset.mem_image_of_mem _ b.2) (r.micro i b)

abbrev route (X : r.poses A i) (t : r.threads P A i) :=
  r.joints A i X t.1 t.2

abbrev pitch (t : r.threads P A i) :=
  (r.micro i t.1).fee ((r.s i).score t.1) t.2

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {R} (D : Vox R p C)

lemma cut_chip (X : r.poses A i) :
    r.cut D P A i X = D.weave.weave (r.hooks R P A i)
      (fun b => D.chip (r.x b) (P.bits b) (r.joints A i X b) ((r.s i).score b)) := by
  unfold cut Vox.panelCut Weaver.tuck
  refine (D.weave.weave_reindex _ _ (r.zoomEquiv A i)).symm.trans ?_
  exact congrArg (D.weave.weave (r.hooks R P A i)) (funext fun b =>
    D.signalCut_eq _ _ _ _ _ _ (Finset.mem_image_of_mem _ b.2))

lemma cut_eq (X : r.poses A i) :
    r.cut D P A i X = D.weave.weave (r.staves R P A i)
      (fun t => D.leaf (r.x t.1) (r.route P A i X t) (r.pitch P A i t)) := by
  rw [cut_chip]
  exact (D.weave.weave_thread (r.hooks R P A i) (r.chipStaves R P A i)
    (fun b j => D.leaf (r.x b) (r.route P A i X ⟨b,j⟩) (r.pitch P A i ⟨b,j⟩))).symm

end Station

end OAI.NumberTheory.Langlands.LatticeModifications
