module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Roller arrows on the lined step -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner

open scoped Ac
open Filter

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {s : F.Setting} [Serre.Available.{0}]
  (l : F.Liner s) {x y z : F.seeds.Obj} {p : F.Token}

abbrev line (x p) (hx : F.roll.live x p) := s.see (l.wire x p hx)

abbrev strand (hx : F.roll.live x p) (hy : F.roll.live y p) (a : Shoot M x.1.1 y.1.1) :
    Bench.Thread.Arr (l.wire x p hx) (l.wire y p hy) :=
  fun i => Rollout.edge M i (F.stamp.batch i) (a.val i) (p.val.box i)

def edge (hx : F.roll.live x p) (hy : F.roll.live y p) (a : Shoot M x.1.1 y.1.1) :
    Mor (l.line x p hx) (l.line y p hy) :=
  s.arr (l.strand hx hy a)

lemma same (hx : F.roll.live x p) (hy : F.roll.live y p)
    {a b : Shoot M x.1.1 y.1.1} (h : a.Same F.U b) :
    l.edge hx hy a = l.edge hx hy b :=
  s.same (h.mono fun _ e => by unfold strand; rw [e])

lemma read_edge (e : F.seeds.edge x y) (hx hy) :
    l.edge hx hy (F.hedge.grove.shoot F.eff e) = l.read hx hy (F.stroke e p) := rfl

variable [Rollout.Tools]


lemma edge_id (hx : F.roll.live x p) :
    l.edge hx hx (Shoot.id M _) = aid _ := by
  rw [← (s.see.map_aid (l.wire x p hx)),← s.passive]
  apply s.same
  exact .of_forall fun i => ((Rollout.Tools.facts M i _).id _ _).trans (AF.map_aid _ _).symm

lemma edge_seq (hx : F.roll.live x p) (hy : F.roll.live y p) (hz : F.roll.live z p)
    (a : Shoot M x.1.1 y.1.1) (b : Shoot M y.1.1 z.1.1) :
    l.edge hx hz (a.seq b) = l.edge hx hy a ≫ₐ l.edge hy hz b := by
  unfold edge
  rw [← s.seq]
  apply s.same
  exact .of_forall fun i => (Rollout.Tools.facts M i _).seq (a.val i) (b.val i) _

omit [Rollout.Tools] in
lemma Tracks.ext {l : F.Liner s} (t : l.Tracks) (hy : F.roll.live y p)
    {f g : Mor (F.roll.obj x p) (F.roll.obj y p)}
    (e : l.view.map f ≫ₐ l.row y p hy = l.view.map g ≫ₐ l.row y p hy) : f = g := by
  obtain ⟨r,h⟩ := t.split _ _ hy
  apply t.scale.faithful_one
  simpa only [Mor.seq_assoc,h,Mor.seq_aid] using congrArg (· ≫ₐ r) e

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner
