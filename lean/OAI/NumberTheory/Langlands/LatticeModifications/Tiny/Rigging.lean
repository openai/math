module

import OAI.NumberTheory.Langlands.AcReassociation

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Ticket.Audience
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Ticket.Shortfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
import OAI.NumberTheory.Langlands.OrientKnot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural

/-!
# Rigging

The annual wire and local decomposition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

section
variable {N C : Ac.{0}} [Tensor N] {F : AF N C}

private lemma insertion (a : Active F)
    {P P' Q W W' L R : N}
    (m : Mor (P ⊗ₒ Q) W) (n : Mor (P' ⊗ₒ Q) W')
    (f : Mor (F P) (F P')) (g : Mor (F W) (F W'))
    (h : a.wr f Q ≫ₐ F.map n = F.map m ≫ₐ g)
    (y : Mor L (Q ⊗ₒ R)) :
    a.wr f L ≫ₐ F.map (Insert.one n y) =
      F.map (Insert.one m y) ≫ₐ a.wr g R := by
  have k : a.wr f (Q ⊗ₒ R) ≫ₐ F.map (tAssoc ..).inv =
      F.map (tAssoc ..).inv ≫ₐ a.wr (a.wr f Q) R := by
    calc
      _ = F.map (tAssoc ..).inv ≫ₐ F.map (tAssoc ..).hom ≫ₐ
          a.wr f (Q ⊗ₒ R) ≫ₐ F.map (tAssoc ..).inv := by
        rw [← Mor.seq_assoc,← F.map_seq,IsoA.inv_hom,F.map_aid,Mor.aid_seq]
      _ = _ := by
        rw [← raₐ% a.wr_assoc,← F.map_seq,IsoA.hom_inv,F.map_aid,Mor.seq_aid]
  simp only [Insert.one, F.map_seq, Mor.seq_assoc]
  rw [raₐ% a.wr_natural,raₐ% k,← a.wr_passive,← a.wr_seq,h,a.wr_seq,a.wr_passive]

end

section
variable (B) (i : I) (p : Pkt (B.N i) Grade) (j : p.idx)

def entrance (A : Tokens) :
    Mor (B.V i A ⊗ₒ (p.term j).aux) (B.wire i p) := by
  classical
  exact if h : word (p.term j) = A then
    h ▸ (B.orient i (p.term j) ≫ₐ B.into i p j) else 0

lemma entrance_word :
    entrance B i p j (word (p.term j)) = B.orient i (p.term j) ≫ₐ B.into i p j := by
  simp [entrance]

lemma admitTerm (q : Pkt (B.N i) Grade) (k : q.idx)
    (A D C : Tokens)
    (x : deg A = (p.term j).g) (y : deg D = (q.term k).g)
    (z : deg C = ((p.term j).mul (q.term k)).g) :
    entrance B i p j A ⊗ₐ entrance B i q k D ≫ₐ B.mult i p q =
      (tInterchange ..).hom ≫ₐ (B.book i).mul A D C ▷ₐ ((p.term j).aux ⊗ₒ (q.term k).aux) ≫ₐ
        entrance B i (p.mul q) (j,k) C := by
  have a : word (p.term j) = A := word_of x
  have b : word (q.term k) = D := word_of y
  have c : word ((p.mul q).term (j,k)) = C := word_of z
  subst A D C
  rw [entrance_word,entrance_word,entrance_word,tMap_seq,Mor.seq_assoc,B.into_mult,
    ← Mor.seq_assoc,B.orient_knot _ _ _ x y z,Mor.seq_assoc,Mor.seq_assoc]
  rfl

end

namespace Ticket

variable (t : Ticket o) (p q : Poster x w)
variable (i : v.Years) (k : v.machine.Mask i)

abbrev frontSheet := B.wire i.2 (p.notice.box i.2)
abbrev backSheet := B.wire i.2 ((t.playbill p).box i)

def socket :=
  Patch.pin (t.fan i.2) (entrance B i.2 (t.extra i.2) () (t.beacon i.2)) (t.flare.p i k)

def plug :
    Mor (frontSheet p i ⊗ₒ t.left i) (t.backSheet p i ⊗ₒ t.right i) :=
  Insert.one (B.mult _ _ _) (t.socket i k)

lemma wiredMeet (m : MX B p.notice.box q.notice.box) :
    (U i.2).eye.active.wr (o.till.map m i.2) _ ≫ₐ (U i.2).eval.map (t.plug q i k) =
      (U i.2).eval.map (t.plug p i k) ≫ₐ
        (U i.2).eye.active.wr ((m.wr t.extra).glow U i.2 (v.mask i.2)) _ := by
  let e := (U i.2).eye
  have h := congrArg e.map (insertion _ _ _ _ _
    (B.mult_wr i.2 (m.val i.2 (v.mask i.2)) (t.extra i.2)) (t.socket i k))
  rw [e.map_seq,e.map_seq,e.map_wr,e.map_wr] at h
  exact h

abbrev boxSeat := (p.notice.box i.2).idx

variable (j : (boxSeat p i).el)

abbrev title := written p i.2 j
abbrev finale := title p i j ∪ t.beacon i.2
abbrev guest := ((p.notice.box i.2).term j).aux

abbrev stageLeft := B.V i.2 (title p i j) ⊗ₒ t.flare.D i
abbrev stageRight := B.V i.2 (t.finale p i j) ⊗ₒ t.flare.E i

abbrev landing := (guest p i j ⊗ₒ t.battery i.2) ⊗ₒ t.fan i.2

def upstairs :
    Mor (t.stageLeft p i j ⊗ₒ t.landing p i j) (frontSheet p i ⊗ₒ t.left i) :=
  (Patch.front ..).hom ≫ₐ entrance B i.2 _ j _ ▷ₐ _

def exit :
    Mor (t.stageRight p i j ⊗ₒ t.landing p i j) (t.backSheet p i ⊗ₒ t.right i) :=
  (tInterchange ..).hom ≫ₐ entrance B i.2 ((t.playbill p).box i) (j, ()) _ ▷ₐ _

lemma stairs (d : t.Split p i.2 j) :
    t.upstairs p i j ≫ₐ t.plug p i k =
      (t.flare.plug i k (title p i j)) ▷ₐ _ ≫ₐ t.exit p i j :=
  Patch.patch (t.fan i.2) _ _ _ _ _
    (admitTerm B i.2 (p.notice.box i.2) j (t.extra i.2) () _ _ (t.finale p i j)
      d.left d.right (by rw [finale,title,deg_union d.disjoint,d.left,d.right]; rfl))
    (t.flare.p i k)

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
