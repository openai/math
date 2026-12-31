module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rumble
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Voice
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Riding on the core
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open DG PIT
open scoped Ac
variable {I J D : Type} [AddCommGroup D] {p : D → Prop}
    {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

namespace Rod
variable {G : Type} [AddCommGroup G] (x : Rod K G) (c d : Atom K G)

private theorem cancel (a) :
    (x.tether c a).seq (x.untether c a) = Ent.id _ _ _ := by
  rw [tether, untether, Ent.ofEq_seq, IsoA.hom_inv]
  rfl

private theorem cancel' (a) :
    (x.untether c a).seq (x.tether c a) = Ent.id _ _ _ := by
  rw [tether, untether, Ent.ofEq_seq, IsoA.inv_hom]
  rfl

private theorem cross (f) (a) :
    (x.joinCar c d f a).seq (x.tether d a) =
      (x.tether c a).seq (x.sideEntry c d f a) := by
  rw [sideEntry, ← Ent.seq_assoc (x.tether c a), cancel, Ent.id_seq]

private theorem vert (a) :
    (Ent.id _ _ _).seq (x.tether c a) =
      (x.tether c a).seq (Ent.id _ _ _) := by rw [Ent.id_seq, Ent.seq_id]

private def joinPush {a b : K} (u : Mor a b) :
    Ent x.gear x.B.A (x.twinned c a) (x.twinned c b) :=
  .ofEq _ _ rfl (x.B.A.wl (x.wires c.aux) (x.B.F.map (x.wires.map u)))

private theorem shove {a b : K} (u : Mor a b) :
    (x.joinPush c u).seq (x.tether c b) =
      (x.tether c a).seq (x.sidePush c u) := by
  rw [joinPush, sidePush, tether, tether, Ent.ofEq_seq, Ent.ofEq_seq,
    x.B.A.wl_passive, buckle, buckle, AF.iso_hom, AF.iso_hom,
    ← AF.map_seq, ← AF.map_seq]
  have h := x.wires.mul_nat (aid c.aux) u
  rw [AF.map_aid] at h
  rw [h]

end Rod

namespace Lot.Mount
variable {x : Lot K I} {k : AF N K} (M : x.Mount k)
   {C : Ac.{0}} {T : (x.seeds p).Trace C}
   (h : x.hedge.Voice T)

section
omit [Tensor N]

private def clip (c : (x.core.seeds p).Obj) (a : N) :
    (x.seeds p).edge ((M.carriage p).sit ((x.take p).obj c) a)
      ((x.take p).obj ((M.rumble p).sit c a)) :=
  x.grove.hor p
    ((M.carriage p).sit ((x.take p).obj c) a).1
    ((x.take p).obj ((M.rumble p).sit c a)).1
    (x.tether M.free c.1.val (k a)) c.2

private def unclip (c : (x.core.seeds p).Obj) (a : N) :
    (x.seeds p).edge ((x.take p).obj ((M.rumble p).sit c a))
      ((M.carriage p).sit ((x.take p).obj c) a) :=
  x.grove.hor p
    ((x.take p).obj ((M.rumble p).sit c a)).1
    ((M.carriage p).sit ((x.take p).obj c) a).1
    (x.untether M.free c.1.val (k a)) c.2

private def strap (c : (x.core.seeds p).Obj) (a : N) :
    IsoA (T.obj ((M.carriage p).sit ((x.take p).obj c) a))
      (T.obj ((x.take p).obj ((M.rumble p).sit c a))) where
  hom := T.say (M.clip c a)
  inv := T.say (M.unclip c a)
  hom_inv := h (.seq (.edge (M.clip c a)) (.edge (M.unclip c a))) (.id _)
    (.of_forall fun i => (x.rod i).cancel (c.1.val.atom i) (k a))
  inv_hom := h (.seq (.edge (M.unclip c a)) (.edge (M.clip c a))) (.id _)
    (.of_forall fun i => (x.rod i).cancel' (c.1.val.atom i) (k a))

private theorem edge {c d} (e : (x.core.seeds p).edge c d) (a : N) :
    T.say ((M.carriage p).edge ((x.take p).map e) a) ≫ₐ (M.strap h d a).hom =
      (M.strap h c a).hom ≫ₐ T.say ((x.take p).map ((M.rumble p).edge e a)) := by
  refine h (.seq (.edge ((M.carriage p).edge ((x.take p).map e) a)) (.edge (M.clip d a)))
    (.seq (.edge (M.clip c a)) (.edge ((x.take p).map ((M.rumble p).edge e a))))
    (.of_forall fun i => ?_)
  cases e with
  | @horizontal v w f _ =>
    exact (x.rod i).cross (v.val.atom i) (w.val.atom i) (f.shoot i) (k a)
  | vertical v _ => exact (x.rod i).vert (v.val.atom i) (k a)

private theorem push (c) {a b : N} (u : Mor a b) :
    T.say ((M.carriage p).push ((x.take p).obj c) u) ≫ₐ (M.strap h c b).hom =
      (M.strap h c a).hom ≫ₐ T.say ((x.take p).map ((M.rumble p).push c u)) :=
  h (.seq (.edge ((M.carriage p).push ((x.take p).obj c) u)) (.edge (M.clip c b)))
    (.seq (.edge (M.clip c a)) (.edge ((x.take p).map ((M.rumble p).push c u))))
    (.of_forall fun i => (x.rod i).shove (c.1.val.atom i) (k.map u))

end
include h

theorem rides {s : ActionA C N} (r : (M.carriage p).Rides T s) :
    (M.rumble p).Rides
      ⟨fun c => T.obj ((x.take p).obj c), fun e => T.say ((x.take p).map e)⟩ s := by
  obtain ⟨i,f,g⟩ := r
  refine ⟨fun c a => (i _ a).trans (M.strap h c a), ?_, ?_⟩
  · intro c d e a
    dsimp only
    rw [IsoA.trans_hom, IsoA.trans_hom, raₐ% f, edge, Mor.seq_assoc]
  · intro c a b u
    dsimp only
    rw [IsoA.trans_hom, IsoA.trans_hom, raₐ% g, push, Mor.seq_assoc]

end Lot.Mount
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
