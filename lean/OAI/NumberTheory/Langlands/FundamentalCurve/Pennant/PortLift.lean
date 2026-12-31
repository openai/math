module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.MapLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedCovers
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor

/-!
# Stage lift and move with spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pennant

open ArithmeticIntersections
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

section

variable (X : Pennant P L G) (S : HStage R) (A : R.N)

/-- Slot with spectator. -/
abbrev portSlot (w) (f) :=
  (X.slotH S w f).obj ⊗ₒ (S.F.bundle A).obj

/-- Evaluation with spectator; here the source is already presented as
a single wire. -/
def portEval (w : ℝ) (f) (n : WireClass.all.OK (X.T w)) :
    Mor (S.H.obj (S.F (n.inN ⊗ₒ A))) (X.portSlot S A w f) :=
  S.H.obj.map (S.F.mul _ _).inv ≫ₐ S.eval X.label _ _ n ⊗ₐ aid _

def portRad (p : Nat.Primes) (u w) (f) :
    Mor (X.portSlot S A u f) (X.portSlot S A w f) :=
  (S.slots X.label).rad p _ _ f ⊗ₐ aid _

end

namespace Ready

variable {X : Pennant P L G} {l : t.Label G}
variable {S : HStage R} {f : Profile G}
variable (hx : X.Ready S l f)
include hx

theorem covers_port_rad (A : R.N) {p u w} (hp : p ∈ t.uses) (huw : u ≤ w) :
    S.realize.c.Covers (X.portCmp S u f A) (X.portCmp S w f A)
      (X.portRad S A p u w f) (X.rad p u w f ⊗ₐ aid _) :=
  S.realize.cT.covers_tensor
    (hx.stage.covers_rad (hx.ok _) (hx.use hp) (by gcongr))
    (AF.Covers.refl (S.realize.ciso A).hom_isIso)

theorem covers_port_eval (A : R.N) {w} (hw : 0 ≤ w + X.shift)
    (n : WireClass.all.OK (X.T w)) :
    S.realize.c.Covers (S.realize.ciso (n.inN ⊗ₒ A)).hom (X.portCmp S w f A)
      (X.portEval S A w f n) (X.eval w f ⊗ₐ aid _) := by
  have h := S.realize.cT.covers_tensor
    (hx.stage.covers_eval (hx.ok _) hw n)
    (AF.Covers.refl (S.realize.ciso A).hom_isIso)
  have h2 := (S.realize.covers_mul_inv n.inN A).seq h
  rw [← Mor.aid_seq (X.eval w f ⊗ₐ aid _)]
  exact h2

variable {T : HStage R} {m : Arith.BasedTMap S.F T.F} {g}

theorem covers_port_move_rad (A : R.N) (hy : X.Ready T l g) (mv : X.Moves S T m f g)
    {p u w} (hp : p ∈ t.uses) (huw : u ≤ w) :
    m.c.Covers (X.portMove S T m u f g A) (X.portMove S T m w f g A)
      (X.portRad S A p u w f) (X.portRad T A p u w g) :=
  m.cT.covers_tensor (hx.covers_move_rad hy mv hp huw)
    (AF.Covers.refl (m.ciso A).hom_isIso)

theorem covers_port_move_eval (A : R.N) (hy : X.Ready T l g) (mv : X.Moves S T m f g)
    {w} (hw : 0 ≤ w + X.shift) (n : WireClass.all.OK (X.T w)) :
    m.c.Covers (m.ciso (n.inN ⊗ₒ A)).hom (X.portMove S T m w f g A)
      (X.portEval S A w f n) (X.portEval T A w g n) :=
  (m.covers_mul_inv n.inN A).seq
    (m.cT.covers_tensor (hx.covers_move_eval hy mv hw n)
      (AF.Covers.refl (m.ciso A).hom_isIso))

end Ready
end OAI.NumberTheory.Langlands.FundamentalCurve.Pennant

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pennant

open ArithmeticIntersections
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {X Y : Pennant P L G} {l : t.Label G}
variable {S : HStage R} {f : Profile G}

variable (A B : R.N)

/-- Tape arrow as a wire arrow. -/
abbrev Port.onTape (a : X.Port Y (R.ofN A) (R.ofN B)) (w : ℝ)
    (n : WireClass.all.OK (X.T w)) (n' : WireClass.all.OK (Y.T w)) :
    Mor (n.inN ⊗ₒ A) (n'.inN ⊗ₒ B) :=
  a.tape w

namespace Port.Valid

variable {a : X.Port Y (R.ofN A) (R.ofN B)}
variable (ha : a.Valid l) (hx : X.Ready S l f) (hy : Y.Ready S l f)
include ha hx hy

theorem covers (u) :
    S.realize.c.Covers (X.portCmp S u f A) (Y.portCmp S u f B)
      (a.slotH A B S u f) (a.slot u f) := by
  obtain ⟨p,hp⟩ := hx.some_prime
  obtain ⟨w,huw,hw,hw',hb⟩ := X.exists_large Y u f.mass
  have n : WireClass.all.OK (X.T w) := hx.neutral hw.le
  have n' : WireClass.all.OK (Y.T w) := hy.neutral hw'.le
  apply AF.Liftable.covers
  apply AF.Liftable.of_post _ (hy.covers_port_rad B hp huw).liftable S.faithful
    ((R.ofN B).tensorRight.exactC.map_monic
      (hy.ambient.valid.rad_monic (hy.use hp)
        (hy.ok _).toSlotOK (by gcongr)))
  rw [← ha.rad hp huw hx.slotOK]
  apply (hx.covers_port_rad A hp huw).liftable.seq
  apply AF.Liftable.of_pre _ (hx.covers_port_eval A hw.le n).liftable S.faithful
    ((R.ofN A).tensorRight.exactC.map_epic
      (hx.ambient.valid.eval_epic (hx.ok _).toSlotOK hb))
  erw [ha.eval hw hw' hx.slotOK]
  exact ((S.covers_wire (a.onTape A B w n n')).seq
    (hy.covers_port_eval B hw'.le n')).liftable

theorem radH {p u w} (hp : p ∈ t.uses) (huw : u ≤ w) :
    X.portRad S A p u w f ≫ₐ a.slotH A B S w f =
      a.slotH A B S u f ≫ₐ Y.portRad S B p u w f :=
  ((hx.covers_port_rad A hp huw).seq (ha.covers A B hx hy w)).congr
    ((ha.covers A B hx hy u).seq (hy.covers_port_rad B hp huw))
    S.faithful (ha.rad hp huw hx.slotOK)

theorem evalH {w} (hw : 0 < w + X.shift) (hw' : 0 < w + Y.shift)
    (n : WireClass.all.OK (X.T w)) (n' : WireClass.all.OK (Y.T w)) :
    X.portEval S A w f n ≫ₐ a.slotH A B S w f =
      S.H.obj.map (S.F.map (a.onTape A B w n n')) ≫ₐ Y.portEval S B w f n' :=
  ((hx.covers_port_eval A hw.le n).seq (ha.covers A B hx hy w)).congr
    ((S.covers_wire (a.onTape A B w n n')).seq (hy.covers_port_eval B hw'.le n'))
    S.faithful (ha.eval hw hw' hx.slotOK)

theorem covers_move {T : HStage R} {m : Arith.BasedTMap S.F T.F} {g}
    (hx' : X.Ready T l g) (hy' : Y.Ready T l g)
    (mx : X.Moves S T m f g) (my : Y.Moves S T m f g) (u) :
    m.c.Covers (X.portMove S T m u f g A) (Y.portMove S T m u f g B)
      (a.slotH A B S u f) (a.slotH A B T u g) := by
  obtain ⟨p,hp⟩ := hx.some_prime
  obtain ⟨w,huw,hw,hw',hb⟩ := X.exists_large Y u g.mass
  apply AF.Covers.of_post _ (hy.covers_port_move_rad B hy' my hp huw)
    ((hy'.covers_port_rad B hp huw).monic T.faithful
      ((R.ofN B).tensorRight.exactC.map_monic
        (hy.ambient.valid.rad_monic (hy.use hp) (hy'.ok _).toSlotOK (by gcongr))))
  rw [← ha.radH A B hx hy hp huw, ← ha.radH A B hx' hy' hp huw]
  apply (hx.covers_port_move_rad A hx' mx hp huw).seq
  have n : WireClass.all.OK (X.T w) := hx.neutral hw.le
  have n' : WireClass.all.OK (Y.T w) := hy.neutral hw'.le
  apply AF.Covers.of_pre _ (hx.covers_port_move_eval A hx' mx hw.le n)
    ((hx'.covers_port_eval A hw.le n).epic T.faithful
      ((R.ofN A).tensorRight.exactC.map_epic
        (hx.ambient.valid.eval_epic (hx'.ok _).toSlotOK hb)))
  rw [ha.evalH A B hx hy hw hw' n n', ha.evalH A B hx' hy' hw hw' n n']
  exact (m.covers_wire (a.onTape A B w n n')).seq
    (hy.covers_port_move_eval B hy' my hw'.le n')

end Port.Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.Pennant
