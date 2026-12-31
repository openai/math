module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Send
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Again
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Anchored.Echo
import OAI.NumberTheory.Langlands.WidenProjection
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires

/-!
# The sample square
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

variable {H : J → Type} {Z : ∀ i, UFrame (H i)} {π : (V.bind Z).Reindex U}

theorem Spans.scanOfDense [SpanLaw] [DayLaw] [SealLaw] [Lab.BookLaw] [BareLaw]
    [Price.InitialAPI]
    (w : P.Spans U r)
    (a : P.yr.Choir π p s F m) (d : P.wide.Choir π p s F m)
    (valid : (P.yr.clips π F m).Valid)
    (dense : (P.yr.scene U F m).Dense c ((P.yr.clips π F m).forget F.plainHead.eff)) :
    P.widen U c F m ≫ (bareDepot K c).scan P.wide π F m =
      (bareDepot K c).scan P.yr π F m ≫ P.widenSend c π F m := by
  let full := w.bracket ⟨a.full, d.full⟩ c
  let law := BareLaw.valid K c
  let wid := full.toWidening.pre ((P.yr.clips π F m).forget F.plainHead.eff)
    (Graph.Map.loop_surj_box (fun _ e => ⟨e,rfl⟩) (fun _ e => ⟨e,rfl⟩))
  let ang := dense.anchored (a.full.choose_spec.lights c).ready
  obtain ⟨t, ht, wt⟩ := w.pieces π
  refine ang.echo wid (f := P.widenRow c π F m) (x := P.yr.clipRows π F m c)
    (y := P.wide.clipRows π F m c)
    full.left.staff.bound.choose_spec full.right.staff.bound.choose_spec
    (a.stock law.toLaw) (d.stock law.toLaw) (valid.total _) (law.sampled a) (law.sampled d) ?_ ?_ ht
  · filter_upwards [wt, a.rows, d.rows] with i hw ha hd
    exact hw.passport ⟨ha, hd⟩ c
  · filter_upwards [wt, a.rows, d.rows] with i hw ha hd
    exact (hw.bracket ⟨ha, hd⟩ c).toWidening.hem

theorem Spans.send [SpanLaw] [DayLaw] [SealLaw] [Lab.BookLaw] [BareLaw]
    [Price.InitialAPI]
    (w : P.Spans U r)
    (a : P.yr.Choir π p s F m) (d : P.wide.Choir π p s F m) (c) :
    (P.yr.repeatBook π F m c).book.Passport (P.wide.repeatBook π F m c).book (.id _) r
      (P.widenSend c π F m) := by
  obtain ⟨t, ht, wt⟩ := w.pieces π
  let law := (BareLaw.valid K c).toLaw
  refine (Widen.send_id (a.stock law) (d.stock law) ?_ ht w.pos).2
  filter_upwards [wt, a.rows, d.rows] with i hw ha hd
  exact hw.passport ⟨ha, hd⟩ c

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
