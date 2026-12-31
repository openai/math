module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Viewer
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Cashier

/-!
# Vanishing readings through enlarged studio: strict seeds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory _root_.Filter DG Emission Oriel WhFull Wage
open Licence

-- Keep large parameters folded.
set_option backward.isDefEq.lazyProjDelta false

open FullTest Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  {P : Bonus.Port K T} {c : Seal.Mode} {s : ℕ → ℕ}
  {π : (I → Tokens) → Prop} {e : P.Extension} {z : P.Sibling c e}

namespace StrictTester

variable {σ : Stamp (studio P π)}
  {p : Posted σ (Lab.orthant P.F) c (P.A.sec c) z.seeds}
  (a : Viewer (P.F.degrees s) p) (j : P.V)

abbrev reader := Wage.reader (z := z) (Y := σ.pull a.Y) a.source j

abbrev readback : Readback p.mail (reader a j) where
  see := a.w.seen
  rewind := a.iso

lemma frame (t h) : (readback a j).frame t h = a.pinned j t h := a.frame j t h

lemma qty (x : (stock P π).Packet) :
    (reader a j).qty x = j.val.width + x.val.tag.width := by
  change 0 + j.val.width + x.val.tag.width = _
  rw [zero_add]

variable {a j} [CashierLaw] {b d}

lemma warrants (h : P.x.Age P.U b s d P.F P.m) (arm : (stock P π).Arsenal s)
    (cert : e.Certified) :
    (reader a j).Warranted (P.key j) (Iso.refl _) :=
  (CashierLaw.cashier P h).strict _ _ a.good_pull arm cert

lemma authorized [SparseLaw] (h : P.x.Age P.U b s d P.F P.m) (arm : (stock P π).Arsenal s)
    (cert : e.Certified) (u : σ.Supplied (P.F.degrees s)) :
    (readback a j).Authorized (P.key j) (Iso.refl _) := by
  refine ⟨a.good_pull,(warrants h arm cert).1,fun x => ?_,fun T hx => ?_⟩
  · rw [qty]
    exact j.property.width.supports.add x.ok.approaches.supports
  refine a.detects u (richSet_of_upper (P.F.pack j.val.width) (fun x => ?_) hx)
  rw [qty,map_add]; rfl

end StrictTester

namespace LooseTester

variable {σ : Stamp (studioL P π)}
  {p : Posted σ (Lab.orthant P.F) c (P.A.sec c) z.seeds}
  (a : Viewer (P.F.degrees s) p) (j : P.V)

abbrev reader := Wage.readerL (z := z) (Y := σ.pull a.Y) a.source j

abbrev readback : Readback p.mail (reader a j) where
  see := a.w.seen
  rewind := a.iso

lemma frame (t h) : (readback a j).frame t h = a.pinned j t h := a.frame j t h

lemma qty (x : (stock P π).PacketL) :
    (reader a j).qty x = j.val.width + x.val.tag.width := by
  change 0 + j.val.width + x.val.tag.width = _
  rw [zero_add]

variable {a j} [CashierLaw] {b d}

lemma warrants (h : P.x.Age P.U b s d P.F P.m) (arm : (stock P π).Arsenal s)
    (cert : e.Certified) :
    (reader a j).Warranted (P.key j) (Iso.refl _) :=
  (CashierLaw.cashier P h).loose _ _ a.good_pull arm cert

lemma authorized [SparseLaw] (h : P.x.Age P.U b s d P.F P.m) (arm : (stock P π).Arsenal s)
    (cert : e.Certified) (u : σ.Supplied (P.F.degrees s)) :
    (readback a j).Authorized (P.key j) (Iso.refl _) := by
  refine ⟨a.good_pull,(warrants h arm cert).1,fun x => ?_,fun T hx => ?_⟩
  · rw [qty]
    exact j.property.width.supports.add x.ok.approaches.supports
  refine a.detects u (richSet_of_upper (P.F.pack j.val.width) (fun x => ?_) hx)
  rw [qty,map_add]; rfl

end LooseTester

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
