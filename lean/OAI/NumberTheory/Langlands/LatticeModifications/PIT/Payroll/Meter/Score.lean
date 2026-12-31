module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Mix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Worn

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {i : I} {J : I → Type} {m : I → Marker}


namespace Meter
variable (g : Meter (Plate p)) {a : Batch M.N}

def signed (i : I) (A : Tokens) (r : Slip M i) :=
  g.test (fun P => P.signed i A r)

def plain (i : I) (A : Tokens) :=
  g.test (fun P => P.cut i A)

def claim (R : Receipts M a) (i : I) :=
  g.test (fun P => P.claim R i)

lemma annual (R : Receipts M a) (l : (p i).Full)
    (wd : ∀ j, deg (word ((a i).term j)) = ((a i).term j).g) :
    (p i).ν (g.claim R i) = ∑ j, (M.bench i).rank ((a i).term j).aux *
      (p i).ν (g.signed i (word ((a i).term j)) (R i j)) := by
  let d := Dial.basic wd
  obtain ⟨w⟩ := l.runs
  obtain ⟨k⟩ := g.fuse (a := d.seam w)
    (fun j P => P.signed i _ (R i j)) (fun P => P.claim R i)
    (fun P => d.seam_cut w l.toGood.bright P (R i))
  exact mix l ⟨k.iso⟩

open scoped Topology

lemma thin_of_signed {b : Sheet M.N D} {R : Receipts M b.box} (l : ∀ i, (p i).Full)
    (adj : s.Adjusted) (hb : Marked s m b) (hR : Receipts.Valid s.U R)
    (per : ∀ A r, Worn s b.tag.width m A → Auth s A r →
      Tendsto (fun i => weight M b.box i * (p i).ν (g.signed i (A i) (r i))) s.U.f (𝓝 0)) :
    Thin s p (g.claim R) := by
  refine assay (fun i j => (M.bench i).rank ((b.box i).term j).aux)
    (fun i j c => c = (p i).ν (g.signed i (word ((b.box i).term j)) (R i j)))
    (fun _ _ => Bench.rank_nonneg ..) ?_ ?_
  · filter_upwards [hb.term] with i hi c cert
    rw [funext cert]
    exact g.annual R (l i) (fun j => (hi j).1)
  · intro u
    obtain ⟨A,r,z,v,o⟩ := slot adj hb R u
    refine ⟨_,?_, per A r z (v hR)⟩
    filter_upwards [o] with i hi h
    rw [(hi h).slip, word_of (hi h).degree]

end Meter

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
