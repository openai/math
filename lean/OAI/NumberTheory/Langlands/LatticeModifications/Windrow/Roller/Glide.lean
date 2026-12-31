module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Paper
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Chord
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Alignment on live packets -/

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

open Tale

variable {n : F.Token}
    (b : s.ModData q.c.action (See i p)) (t : AT (q.Γ n) (See i p))

private lemma align
    (v : Paper k) (h : r.live x p) (l : F.roll.live x n)
    (static : ∀ {a d} {f : Mor (q.c.F a) (q.c.F d)} {u},
      q.c.vault.holds F.base f → k.Sees x f u → r.Static b h f u) (a) :
    q.c.action.map (t.app (X x)) (aid a) ≫ₐ (b.move _ _).hom =
      ((k.mod n).move _ _).hom ≫ₐ t.app _ := by
  let c : Chord q.c.zip :=
    ⟨_,_,q.row x n l,_,fun e => ((k.mod n).move _ e).symm⟩
  let d : Chord q.c.zip :=
    ⟨_,_,(r.rim x p h).hom,_,fun e => (b.move _ e).symm⟩
  let y e := t.app (s (X x) e)
  suffices m : c.At d (t.app (X x)) y a by
    change t.app _ ≫ₐ (b.move _ _).inv = ((k.mod n).move _ _).inv ≫ₐ _ at m
    apply ((k.mod n).move _ _).inv_isIso.cancel_left.mp
    rw [← raₐ% m,IsoA.inv_hom,Mor.seq_aid,raₐ% IsoA.inv_hom]
  have g := v.plays.good
  refine Chord.recognize _ _ _ g.active g.clear.deep (@v.full) v.bank
    ⟨_,(v.row ..).iso.hom_inv⟩ ⟨_,(r.rim ..).hom_inv⟩ ?_ ?_ a
  · change t.app _ ≫ₐ (b.move _ _).inv =
      ((k.mod n).move _ _).inv ≫ₐ q.c.action.map (t.app (X x)) (aid _)
    apply (q.c.action.unit _).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,Mor.seq_assoc,q.c.action.unit_nat,
      ← b.unit,← (k.mod n).unit,Mor.seq_assoc,
      raₐ% IsoA.inv_hom,raₐ% IsoA.inv_hom,t.natural]
  · intro _ f hf
    obtain ⟨u,j⟩ := v.plays.static x f hf
    exact ⟨_,_,j n l,static hf j,t.natural u⟩

variable {r z}

public lemma Ready.anchor [RoofLaw] (w : r.Ready) (v : Paper k)
    (θ : Follows (z.line T) i.rep s) (h : r.live x p)
    (pin : ∀ a, r.Pin k (θ.move (X x) a)) :
    r.Anchor k x p h (z.observing i θ p) := by
  have g := v.plays.good
  have static : ∀ {a d} {f : Mor (q.c.F a) (q.c.F d)} {u},
      q.c.vault.holds F.base f → k.Sees x f u → r.Static (z.observing i θ p) h f u :=
    fun hf j => w.transfer g (v.gesture x) (pin _) (pin _) hf j
      (r.observed θ _ _) (r.observed θ _ _)
  refine ⟨fun _ t a l => align r _ t v h l static a, ?_,fun hf j => static hf j⟩
  intro t l
  have e := Uses.reads (w.uses z g (v.seat x t) _ (pin _)) (r.observed θ h _) l
  simp only [Paper.seat,Active.wl_aid,Mor.aid_seq] at e
  exact e

end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
