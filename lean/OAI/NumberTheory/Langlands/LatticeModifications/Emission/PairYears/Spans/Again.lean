module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Next
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.SpanPull
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# The replay square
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

theorem Spans.echo [SpanLaw] [DayLaw] [SealLaw] [Lab.BookLaw] [BareLaw]
    (w : P.Spans U r) {f : V.Reindex U}
    (a : P.yr.Again f p s F m) (d : P.wide.Again f p s F m) (c) :
    P.widen U c F m ≫ (bareDepot K c).echo P.wide f F m =
      (bareDepot K c).echo P.yr f F m ≫ (P.pull f).widen V c F (m.pull f) := by
  let src := w.bracket ⟨a.src, d.src⟩ c
  let tgt := (w.pull f).bracket ⟨a.tgt, d.tgt⟩ c
  let i := (BareLaw.valid K c).replayed a
  let j := (BareLaw.valid K c).replayed d
  exact src.square tgt (Lab.Chart.admits _ (Lab.Route.enters_id _))
    i.toPassport j.toPassport ((P.yr.reprise f F m).seeds _) i.gen j.gen

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
