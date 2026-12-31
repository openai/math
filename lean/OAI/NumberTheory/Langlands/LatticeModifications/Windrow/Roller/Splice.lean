module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller.Long
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Lifting a swap at a seed through the rollout -/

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
    {T : Test ι} {i : Link q T}

namespace Roller
variable {s : ActionA (F.V L m) A} {k : q.Cue s}
    (r : Roller i) (z : Track q) {x : F.seeds.Obj}
    {p : T.Packet} {a d : A}

local notation "X" => F.X L m

def tail (g : Gesture k x a) (h : r.live x p)
    (l : r.live (F.plus x g.dest) p) :
    IsoA (q.c.F (r.wire x p h ⊗ₒ a)) (q.c.F (r.wire (F.plus x g.dest) p l)) :=
  (q.c.active.wlIso _ g.iso.iso).trans (q.c.F.iso (r.step x g.dest p h l))

variable {z}

/-- A swap such that the gesture would be read. -/
def Uses (g : Gesture k x a) (u : Knot s z i x a) : Prop :=
  ∀ {p} (h : r.live x p) (l : r.live (F.plus x g.dest) p),
    (obs q T p).map u.hom ≫ₐ (See i p).map g.hop.hom ≫ₐ (r.rim (F.plus x g.dest) p l).hom =
      (r.long z h a).hom ≫ₐ (r.tail g h l).hom

variable {r} {g : Gesture k x a} {u : Knot s z i x a}

lemma Uses.pin (w : r.Raw) (d : r.Uses g u) : r.Pin k u := by
  intro n p j h
  let l := w.plus _ g.dest _ h
  apply (r.tail g h l).hom_isIso.cancel_right.mp
  rw [← d,Mor.seq_assoc,j.reads]
  rfl

lemma Uses.reads (d : r.Uses g u) {h : r.live x p} {b}
    (t : r.Tie b h u) : r.Reads b h g := by
  intro l
  apply ((obs q T p).map_isIso u.hom_isIso).cancel_left.mp
  rw [d h,← t,Mor.seq_assoc]
  rfl

lemma Raw.ray_tail (w : r.Raw) (g : Gesture k x a) {p' : T.Packet}
    (f : p ⟶ p') (h l h' l') :
    q.c.active.wr (r.ray x f h h') a ≫ₐ (r.tail g h' l').hom =
      (r.tail g h l).hom ≫ₐ r.ray _ f l l' := by
  have c := q.c.vault.commute (w.spare _ f h h') g.bank disjoint_compl_left
  exact ((raₐ% c.eq) (q.c.F.map (r.step x g.dest _ h' l').hom)).trans (by
    rw [w.through _ _ _ _ _ l _,← Mor.seq_assoc]
    rfl)

variable [RoofLaw] (z)

lemma Ready.splice (w : r.Ready) (v : q.c.Good) (g : Gesture k x a) :
    ∃ u : Knot s z i x a, r.Uses g u := by
  let y := F.plus x g.dest
  have l p := w.raw.plus x g.dest p
  let t p h : IsoA _ _ :=
    (r.long z h a).trans ((r.tail g h (l p h)).trans (r.rim y p (l p h)).symm)
  have e p h :
      (t p h).hom ≫ₐ (r.rim y p (l p h)).hom =
        (r.long z h a).hom ≫ₐ (r.tail g h (l p h)).hom := by simp [t]
  obtain ⟨b,d⟩ := liftIso w.resolves (w.raw.high x)
    (fun p h => Okay.act T z (w.raw.ok x p h) a) (fun p h => w.raw.ok y p (l p h)) t (by
      intro p p' f h h'
      apply (r.rim y p' (l p' h')).hom_isIso.cancel_right.mp
      rw [Mor.seq_assoc,e,raₐ% wave_long _ _ v _ h, w.raw.ray_tail g _ _ (l p h),
        Mor.seq_assoc,wave_rim _ _ (l p h),← Mor.seq_assoc (t p h).hom, e,Mor.seq_assoc])
  refine ⟨b.trans ((peek i).iso g.hop.symm),?_⟩
  intro p h _
  change (obs q T p).map (b.hom ≫ₐ (peek i).map g.hop.inv) ≫ₐ
    (obs q T p).map ((peek i).map g.hop.hom) ≫ₐ _ = _
  rw [← raₐ% AF.map_seq,Mor.seq_assoc,← AF.map_seq,IsoA.inv_hom,
    AF.map_aid,Mor.seq_aid,d _ h,e]

end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
