module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller.Model
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Band
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Reading on the metal-action side -/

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

abbrev acted (z : Track q) (i : Link q T) (x) (a) :=
  (z.line T).action (peek i (X x)) a

abbrev Knot (s : ActionA (F.V L m) A) (z : Track q) (i : Link q T) (x a) :=
  IsoA (acted z i x a) (peek i (s (X x) a))

def long (h : r.live x p) (a) : IsoA (obs q T p (acted z i x a)) (q.c.F (r.wire x p h ⊗ₒ a)) :=
  ((z.listen T p).move _ a).symm.trans
    (((q.c.action.right a).iso (r.rim x p h)).trans (q.c.zip.zip _ _))

lemma listen_long (h : r.live x p) (a) :
    ((z.listen T p).move _ _).hom ≫ₐ (r.long z h a).hom =
      q.c.zip.aug (r.rim x p h).hom a :=
  IsoA.hom_inv_seq ..

variable {z}

def Tie (b : s.ModData q.c.action (See i p)) (h : r.live x p)
    (u : Knot s z i x a) : Prop :=
  (obs q T p).map u.hom ≫ₐ r.grow x p h b a = (r.long z h a).hom

lemma tie_fit (b : s.ModData q.c.action (See i p)) (h : r.live x p)
    (u : Knot s z i x a) :
    r.Tie b h u ↔ ((z.listen T p).move _ _).hom ≫ₐ (obs q T p).map u.hom =
      (b.move (X x) a).hom := by
  rw [Tie,← ((z.listen T p).move _ _).hom_isIso.cancel_left,listen_long,
    ← r.grows b h, ← Mor.seq_assoc]
  exact (r.grow_iso b h _).cancel_right

lemma observed (θ : Follows (z.line T) i.rep s) (h : r.live x p) (a) :
    r.Tie (z.observing i θ p) h (θ.move (X x) a) :=
  (r.tie_fit _ _ _).mpr rfl

def Pin (k : q.Cue s) (u : Knot s z i x a) : Prop :=
  ∀ {n p} (j : r.Joint n p) (h : r.live x p), r.Tie (j.model k) h u

variable (z) {p' : T.Packet}

lemma wave_rim (f : p ⟶ p') (h : r.live x p) (l : r.live x p') :
    wave q T f (peek i (X x)) ≫ₐ (r.rim x p' l).hom =
      (r.rim x p h).hom ≫ₐ r.ray x f h l :=
  (IsoA.hom_inv_seq ..).symm

lemma wave_long (v : q.c.Good) (f : p ⟶ p') (h : r.live x p) (l : r.live x p') (a) :
    wave q T f (acted z i x a) ≫ₐ (r.long z l a).hom =
      (r.long z h a).hom ≫ₐ q.c.active.wr (r.ray x f h l) a := by
  apply ((z.listen T p).move _ _).hom_isIso.cancel_left.mp
  rw [← raₐ% on_wave,listen_long,raₐ% listen_long,← v.active]
  exact q.c.zip.aug_map (r.wave_rim f h l) _

end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
