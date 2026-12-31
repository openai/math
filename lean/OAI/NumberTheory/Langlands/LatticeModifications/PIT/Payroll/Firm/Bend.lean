module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Modes
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}

namespace Firm
variable (v : Firm s o h B)
include v


lemma rewire {p' q' : Sheet M.N D} {g : MX M p'.box q'.box}
    (hp : Sound s p) (hq : Sound s q) (hp' : Sound s p') (hq' : Sound s q')
    (tp : p.tag = p'.tag) (tq : q.tag = q'.tag)
    (u : Rib p.box p'.box) (r : Rib q.box q'.box)
    (sq : u.hom.seq g = f.seq r.hom) :
    Wage s o h p q k f ↔ Wage s o h p' q' k g := by
  constructor
  · intro w
    have e := v.seq (v.constant (f := u.inv) hp' hp tp.symm)
      (v.seq w (v.constant (f := r.hom) hq hq' tq))
    rwa [← sq, u.inv_hom_seq, Bool.or_false, Bool.false_or] at e
  · intro w
    have e := v.seq (v.seq (v.constant (f := u.hom) hp hp' tp) w)
      (v.constant (f := r.inv) hq' hq tq.symm)
    rwa [sq,MX.assoc,r.hom_inv, MX.seq_id, Bool.or_false,Bool.false_or] at e

variable {a b : Sheet M.N D}

lemma bend (hp : Sound s (a*b*p)) (hq : Sound s (a*b*q))
    (ip : Sound s (a*(b*p))) (iq : Sound s (a*(b*q))) :
    Wage s o h (a*b*p) (a*b*q) k (f.wl (a*b).box) ↔
      Wage s o h (a*(b*p)) (a*(b*q)) k ((f.wl b.box).wl a.box) :=
  v.rewire hp hq ip iq (add_assoc ..) (add_assoc ..) _ _ (Rib.assoc_right _ _ f)

lemma reroute (ap : Sound s (a*p)) (aq : Sound s (a*q))
    (bp : Sound s (b*p)) (bq : Sound s (b*q))
    (r : Rib a.box b.box) (tag : a.tag = b.tag)
    (w : Wage s o h (b*p) (b*q) k (f.wl b.box)) :
    Wage s o h (a*p) (a*q) k (f.wl a.box) := by
  have l := v.constant (f := r.hom.wr _) ap bp (congrArg (· + p.tag) tag)
  have z := v.constant (f := r.inv.wr _) bq aq (congrArg (· + q.tag) tag.symm)
  have y := v.seq (v.seq l w) z
  rw [Bool.or_false,Bool.false_or] at y
  obtain ⟨t,_,g⟩ := MX.tiny (U := s.U) f
  have d : r.hom.Uses s.U (fun _ => ⊥) := r.uses_hom
  have e := d.interchange g (.of_forall fun _ => disjoint_bot_left)
  have c := e.seq (.refl (r.inv.wr _))
  rw [MX.assoc (f.wl _), ← MX.wr_seq, r.hom_inv, MX.wr_id, MX.seq_id] at c
  exact y.same c

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
