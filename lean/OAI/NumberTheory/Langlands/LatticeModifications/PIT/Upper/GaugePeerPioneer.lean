module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.GaugePeerSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Subsidy.Trial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Slide

/-! # Cheap Pioneer (adapted from `TesterTransfer`) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open DG Program

variable {cheap : Addr I → Prop} {p : e.Packet}
variable [RoofLaw] (s : Subsidy e cheap)
include s

namespace Retinue
variable {x : Word e} (a : Song x p) (d : Compatible p x.pkt)
    (y : Word e) (f : Compatible p y.pkt) (w : Away e.st x.text y.text)

include f w

variable (b : e.Basic)
include b

include a d in
private lemma pay_transfer (P : cheap (addr p)) (X : cheap x.text) (Y' : cheap y.text)
    (h : Concert a) (ef : e.Even True (payment x p))
    {g : Pulse M (together x.text y.text)} (sg : e.Switch (x.tag+y.tag) g)
    (eg : e.Even True (x.tag+y.tag)) (l : e.head.lab y.tag = e.head.lab p.val.tag) :
    ∃ r, Slot y r ∧ rk p = rk r ∧ SwitchPath e cheap p r := by
  let c := Course.full e
  have z : c.Basics True := Course.basics_full _
  have Y := deck_compat a d y f w
  have r v : rk p = rk (pair (Y v)) := by
    rw [rk_pair, show rk y.pkt = 1 from y.rank_eq,one_mul]
    exact congrArg (Filter.limUnder e.st.U.f) (wt a v).symm
  have sl := slot a d y f w
  refine ⟨_,sl,r ⊥,?_⟩
  have u := x.with_word y w
  have py := compat₂ (sym f) (sym u) d
  have u₁ : Comparing c p (pair (compat₂ d f u)) :=
    .trans (.ofIso (Edict.right b p).symm)
      ⟨_,(x.boot_pair y w g z b eg sg).whisk_iso _ _⟩
  have u₂ : Comparing c p (pair py) :=
    ((u₁.trans (.ofIso (assoc b d f u).symm)).trans (.ofIso (Edict.braid b _)))
  have u₃ : Comparing c p (pair (Y ⊤)) :=
    u₂.trans (.ofIso (whiskIso py (Y ⊤) (top_perm a d b).some.symm))
  have u₄ := boot_convoy z (candidate a d b h) ef
  have u₅ : Comparing c (pair (Y ⊥)) (pair (Y ⊤)) := ⟨_,u₄.whisk_iso (Y ⊥) (Y ⊤)⟩
  have lt : e.head.lab y.tag = c.test.label (pair (Y ⊤)) := by
    change _ = e.head.lab (y.tag + (obj a ⊤).tag)
    rw [top_tag]
    refine Eq.trans ?_ (b.heading.label_add ..).symm
    change _ = e.head.lab y.tag + e.head.lab (payment x p)
    rw [ef trivial, add_zero]
  have price v : cheap (addr (pair (Y v))) :=
    s.sub (s.union (by rw [y.addr_eq]; exact Y') (s.sub (s.union X P) (footprint a v))) (pairIn _)
  refine (u₃.edge P (price _) (l.symm.trans lt) (r _)).trans
    (u₅.edge (price _) (price _) ?_ ((r _).symm.trans (r _))).symm
  exact (congrArg e.head.lab sl.tag).trans lt

end Retinue

namespace Subsidy
variable {o} (k : Keystone e o)
include k

private lemma move (y : Word e) (P : cheap (addr p)) (Y : cheap y.text)
    (d : Away e.st y.text (addr p)) (l : e.head.lab y.tag = e.head.lab p.val.tag) :
    ∃ r, Slot y r ∧ rk p = rk r ∧ SwitchPath e cheap p r := by
  obtain ⟨x,X,w,u,⟨g,sg⟩,ar,eg⟩ := s.turns k y p l
  obtain ⟨f,h⟩ := Retinue.exists_concert (x := x) (p := p) ar
  refine Retinue.pay_transfer s f (sym (x.compatible u)) y (sym (y.compatible d)) w
    k.basic P X Y h ?_ sg eg l
  intro v
  have add (z) : e.head.lab (x.tag + z) = e.head.lab x.tag + e.head.lab z :=
    k.basic.heading.label_add ..
  unfold Retinue.payment
  rw [add, ← l, ← add]
  exact eg v

lemma path {q : e.Packet} (P : cheap (addr p)) (Q : cheap (addr q))
    (l : e.program.test.label p = e.program.test.label q)
    (r : e.program.test.rank p = e.program.test.rank q) :
    SwitchPath e cheap p q := by
  obtain ⟨y,w,d,Y⟩ := s.fresh p ((own p).join (own q))
  obtain ⟨_,x,u,i⟩ := s.move k y P Y (w.of (.left ..)) d
  obtain ⟨_,z,v,j⟩ := s.move k y Q Y (w.of (.right ..)) (d.trans l)
  exact i.trans ((Slot.pay_rank s Y k.basic x z (u.symm.trans (r.trans v))).trans j.symm)

end Subsidy

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
