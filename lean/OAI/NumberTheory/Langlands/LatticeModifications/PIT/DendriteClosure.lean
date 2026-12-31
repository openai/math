module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Twig
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Bough
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Horizontal insertion law

For the horizontal claim we rearrange back out of the context
case, coherently crossing the packet.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Dendrite

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {B : Playbill M D ι} {T : Turnip M}

private theorem branch (z : Record B.edict B.reader)
    (s : B.Setup) (j : T.Juicy B.edict)
    {a b} (f : B.grove.edge a b) (h : T.Sown B.grove.hedge f.shoot)
    (d : D) (p : B.edict.Packet)
    (l : B.roll.live (a, d) p)
    (n : B.roll.live (b, d) p) :
    IsIso (B.roll.stroke (.horizontal f d) p) := by
  let x : Context M D := ⟨B.stamp, p.val⟩
  have pOK : B.edict.loom.OK p.val := p.ok
  have ok : x.OK B.edict.st :=
    ⟨s.stamp.1, pOK.toParcel.free, s.stamp.2 _ pOK.allowed pOK.usage.spare⟩
  have use (a) : x.Use B.edict.st (B.grove.grain a).w := by
    rw [← Grain.box_use]
    exact ⟨(s.use (a, d) p).1.mono fun _ h => h.symm,
      (s.context (a, d)).before⟩
  have tag (a) : (B.plate (a, d) p.val).tag = (x.sheet * (B.grove.grain a).sheet d).tag := by
    rw [Playbill.plate, Sheet.mul_tag, Sheet.mul_tag, Context.tag, Context.tag]
    exact add_comm ..
  have lit (a) (k : B.roll.live (a, d) p) :
      Lit B.edict.st B.edict.head (B.plate (a, d) p.val) :=
    (s.context (a, d)).lit pOK.toParcel (s.use _ _) k
  have edge := planted z s.station j (s.grown a) (s.grown b) h ok (use a) (use b)
    (d := d) (by rw [← tag]; exact l) (by rw [← tag]; exact n)

  have k := z.good
  have rotate :=
    ((Redress.assocMid k B.stamp.batch f.shoot.mx p.val.box).trans k
      ((Redress.braid k f.shoot.mx p.val.box).wl k _)).trans k
        (Redress.assocRight k _ _ _).symm
  exact ⟨(edge.ofRedress (lit _ l) (lit _ n)
    (.of_eq (tag a)) (.of_eq (tag b)) rotate).iso⟩

theorem dendrite : Dendrite where
  context _ _ k v st _ j seed ha hb ok ua ub l n :=
    have ⟨z⟩ := record k v
    (planted z st j ha hb seed ok ua ub l n).iso
  horizontal f s k v j seed :=
    have ⟨z⟩ := record k v
    branch z s j f seed

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
