module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller.Seam
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Reading a static arrow at any packet -/

public section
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

variable {r} {f : Mor (q.c.F a) (q.c.F d)}

private lemma stroke [RoofLaw] (w : r.Ready) (v : q.c.Good)
    (x) (held : q.c.vault.holds F.base f) :
    ∃ g : Mor (acted z i x a) (acted z i x d), ∀ p (h : r.live x p),
      (obs q T p).map g ≫ₐ (r.long z h d).hom = (r.long z h a).hom ≫ₐ q.c.active.wl _ f := by
  let t p (h : r.live x p) :=
    (r.long z h a).hom ≫ₐ q.c.active.wl _ f ≫ₐ (r.long z h d).inv
  have e p h : t p h ≫ₐ (r.long z h d).hom = (r.long z h a).hom ≫ₐ q.c.active.wl _ f :=
    by simp [t]
  obtain ⟨g,k⟩ := lift w.resolves (w.raw.high x)
    (fun p h => Okay.act T z (w.raw.ok x p h) a) (fun p h => Okay.act T z (w.raw.ok x p h) d)
    t (by
      intro p p' u h h'
      have c := q.c.vault.commute (w.raw.spare x u h h') held disjoint_compl_left
      apply (r.long z h' d).hom_isIso.cancel_right.mp
      rw [Mor.seq_assoc,e,raₐ% wave_long _ _ v _ h,c.eq,Mor.seq_assoc,
        wave_long _ _ v _ h,raₐ% e])
  exact ⟨g,fun p h => by rw [k p h,e]⟩

variable {z} {l : Knot s z i x a} {l' : Knot s z i x d} {u : Mor (s (F.X L m x) a) (s (F.X L m x) d)}

private lemma criterion {h : r.live x p} {b : s.ModData q.c.action (See i p)}
    (e : r.Tie (z := z) b h l) (e' : r.Tie (z := z) b h l')
    {g : Mor (acted z i x a) (acted z i x d)}
    (c : (obs q T p).map g ≫ₐ (r.long z h d).hom =
      (r.long z h a).hom ≫ₐ q.c.active.wl _ f) :
    r.Static b h f u ↔
      (obs q T p).map (l.hom ≫ₐ (peek i).map u) = (obs q T p).map (g ≫ₐ l'.hom) := by
  unfold Tie at *
  conv =>
    rhs
    rw [← (r.grow_iso b h d).cancel_right,AF.map_seq,AF.map_seq,Mor.seq_assoc,
      Mor.seq_assoc,e',c,← e,Mor.seq_assoc]
  exact ((obs q T p).map_isIso l.hom_isIso).cancel_left.symm

lemma Ready.transfer [RoofLaw] (w : r.Ready) (v : q.c.Good)
    (g : ∀ a, Nonempty (Gesture k x a))
    (pin : r.Pin k l) (pin' : r.Pin k l')
    (held : q.c.vault.holds F.base f) (seen : k.Sees x f u)
    {h : r.live x p} {b} (e : r.Tie b h l) (e' : r.Tie b h l') :
    r.Static b h f u := by
  obtain ⟨_,c⟩ := stroke z w v x held
  rw [criterion e e' (c p h)]
  refine congrArg _ (w.check x ((dest_bright i (g a).some).of l.symm)
    (dest_bright i (g d).some) fun n p j h => ?_)
  exact (criterion (pin j h) (pin' j h) (c p h)).mp (j.static h seen)

end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
