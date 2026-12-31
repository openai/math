module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Next
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aligned
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Audit
import OAI.NumberTheory.Langlands.WidenProjection

/-!
# The square for emission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} [Serre.Available.{0}]
    {P : PairYears K S} {Q : PairYears K T} {b : U.Branch V}
    {k : Shift P.yr b Q.yr} {l : Shift P.wide b Q.wide}
    {r t : ℝ} {c : Seal.Mode} {p : P.yr.Buttons} {q : Q.yr.Buttons} {s : ℕ → ℕ}
    {F G : Face} {m : S.Records} {n : T.Records}

private lemma lowers (h : P.Aligned Q k l) (d : l.Air p q s F m n t) :
    Projector.Downgrades (u := P.wide.viewer m) (v := Q.wide.viewer n)
      (k.projector F m n) (l.projector F m n) := by
  obtain ⟨_,src⟩ := d.src
  obtain ⟨_,tgt⟩ := d.tgt
  have ac := d.ignited.stable.accepts d.links src.sound tgt.sound
  intro c d _ sale
  apply h.downs.sail ac src.sound tgt.sound _ sale.sail
  filter_upwards [c.property.usage.valid, d.property.usage.valid] with i hi gi
  intro t ht
  change deg (c.val.w i) t = deg (d.val.w i) t
  exact (ite_eq_right (fun h => ht (hi h))).trans (ite_eq_right (fun h => ht (gi h))).symm

theorem Aligned.emitOfDetects [SpanLaw] [DayLaw] [SealLaw] [BareLaw]
    (h : P.Aligned Q k l)
    (w : P.Spans U r) (v : Q.Spans V r)
    (a : k.Air p q s F m n t) (d : l.Air p q s F m n t)
    (det : (P.yr.screen U F m).Detects c) :
    P.widen U c F m ≫ (bareDepot K c).emit l F m n =
      (bareDepot K c).emit k F m n ≫ Q.widen V c F n := by
  let src := w.bracket ⟨a.src, d.src⟩ c
  let tgt := v.bracket ⟨a.tgt, d.tgt⟩ c
  let i := (BareLaw.valid K c).emits a
  let j := (BareLaw.valid K c).emits d
  obtain ⟨e⟩ := (lowers h d).square src.toWidening tgt.toWidening i j
  exact det.unique (V := Q.wide.venue V c F n) tgt.right.complete
    (fun _ hz => (src.shows hz).trans (j.shows hz))
    (fun _ hz => (i.shows hz).trans (tgt.shows hz)) e

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
