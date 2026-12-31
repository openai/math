module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Gesture
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Credentials at native camera -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : PIT.Machine I}
    {F : PIT.Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}
    {s : ActionA (F.V L m) A}
    (k : q.Cue s)

structure Paper : Prop where
  plays : k.Plays
  row (x n h) : (q.row x n h).IsIso
  full ⦃a d⦄ (f : Mor (q.c.F a) (q.c.F d)) : q.c.vault.holds ⊤ f
  high (x) : ∀ᶠ n in F.studio.test.high, F.roll.live x n

namespace Paper

variable {k} (p : Paper k)
include p

lemma bank : F.room.Bank F.base :=
  (F.U.store_bank ..).mpr p.plays.op.bank

lemma grow_iso (x n h a) : (k.grow x n h a).IsIso :=
  (IsoA.inv_isIso _).seq (((q.c.action.right a).map_isIso (p.row ..)).seq (IsoA.hom_isIso _))

private lemma retract (x) {a d} {f : Mor (q.c.F a) (q.c.F d)}
    {g : Mor (q.c.F d) (q.c.F a)} {u v}
    (e : f ≫ₐ g = aid _) (i : k.Sees x f u) (j : k.Sees x g v) :
    u ≫ₐ v = aid _ :=
  p.plays.detect _ _ ((p.high x).mono fun n h =>
    (p.grow_iso x n h _).cancel_right.mp (by
      rw [AF.map_seq, Mor.seq_assoc,j n h,raₐ% i n h, ← Active.wl_seq,e,
        Active.wl_aid, Mor.seq_aid,AF.map_aid,Mor.aid_seq]))

lemma gesture (x a) : Nonempty (Gesture k x a) := by
  obtain ⟨t,h⟩ := p.plays.good.clear.spans _ a
  obtain ⟨w,hf,hg⟩ := p.plays.good.clear.deep.iso p.bank h
  obtain ⟨u,i⟩ := p.plays.static x _ hf
  obtain ⟨v,j⟩ := p.plays.static x _ hg
  let z := IsoA.mk u v (p.retract x w.hom_inv i j) (p.retract x w.inv_hom j i)
  exact ⟨⟨t,w.hom,w.hom_isIso,hf,z.trans (k.sit ..),fun n l => by
    rw [IsoA.trans_hom,AF.map_seq,Mor.seq_assoc,p.plays.seat]
    exact (raₐ% i n l) _⟩⟩

def seat (x t) : Gesture k x (q.c.via t) where
  dest := t
  via := aid _
  iso := Mor.IsIso.aid _
  bank := by rw [← q.c.F.map_aid]; exact (q.c.vault.bank _).map _
  hop := k.sit x t
  native n h := by rw [p.plays.seat,Active.wl_aid,Mor.aid_seq]

end Paper
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
