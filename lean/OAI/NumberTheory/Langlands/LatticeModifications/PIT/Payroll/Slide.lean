module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Firm.Bend

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


omit [Serre.Available] [AddCommGroup D] in
/-- Good change at every admitted offset (payload). -/
def Seal (s : Station I) (o : Office M D) (x : Qty) {c d} (f : Tape M c d) :=
  ∀ a, o.duo.zone x a →
    Swarm s x c ∧ Swarm s x d ∧ f.Neutral s o.lamp ∧
      ∀ b, f.Fills s (o.duo.cut a b) (o.duo.cut a b)

namespace Firm
variable (v : Firm s o h B)
include v

lemma slide {g : Tape M p.box q.box} (e : p.tag = q.tag) (t : Seal s o p.tag.width g) :
    Toll.Slide (window s o p) (window s o q) (g.airMap s o.lamp) where
  adm := by
    intro a; change o.duo.zone _ _ ↔ o.duo.zone _ _
    rw [e]
  monic z := ((Tape.neutral_iff_air ..).mp (t _ z).2.2.1).monic
  carries {a} z b := by
    obtain ⟨l,r,_,k⟩ := t _ z
    show (g.airMap s o.lamp).push (cap s o p (a+p.tag.yaw) b) = cap s o q (a+q.tag.yaw) b
    rw [← e]
    have u := l.forms v.w.toAnchor.wealth
    have w := r.forms v.w.toAnchor.wealth
    exact le_antisymm
      ((Tape.sends_iff_air ..).mp ((v.w.protect z b).tight l r g) _ _ u w)
      ((Tape.fills_iff_air ..).mp (k b) _ _ u w)

lemma span {c d : Sheet M.N D} {r t : Region M} {g : Tape M c.box d.box}
    (ug : g.Uses s.U r) (uf : f.Uses s.U t)
    (ap : ∀ᶠ i in s.U.f, Disjoint (r i) (t i)) (tag : c.tag = d.tag)
    (sp : Seal s o (c*p).tag.width (g.wr p.box))
    (sq : Seal s o (c*q).tag.width (g.wr q.box)) :
    Wage s o h (c*p) (c*q) k (f.wl c.box) ↔ Wage s o h (d*p) (d*q) k (f.wl d.box) := by
  refine Toll.slide (v.slide (congrArg (· + p.tag) tag) sp)
    (v.slide (congrArg (· + q.tag) tag) sq) ?_

  let G : MX M c.box d.box := fun i _ => g.val i
  have u : G.Uses s.U r := ug.mono fun _ h _ => h
  have e := o.toViewer.airMap_same s (u.interchange uf ap)
  rw [Viewer.airMap_seq,Viewer.airMap_seq] at e
  exact e.symm

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
