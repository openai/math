module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Emit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.IgniteBeam

/-!
# The dispatch square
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

variable [SpanLaw] [DayLaw] [SealLaw] [BareLaw] [HallLaw]
    (h : P.Aligned Q k l) (w : P.Spans U r) (v : Q.Spans V r)
    {B : T.Patch} {g : Face} {i : S.Pad U} {j : T.Pad V}

include h w v

theorem Aligned.emit
    (a : k.Air p q s F m n t) (d : l.Air p q s F m n t) (c) :
    CommSq ((bareDepot K c).emit k F m n)
      (P.widen U c F m) (Q.widen V c F n)
      ((bareDepot K c).emit l F m n) :=
  ⟨(h.emitOfDetects w v a d (HallLaw.dense a.src a.ignited.wide c).detects).symm⟩

theorem Aligned.dispatch [Lab.BookLaw] [CableKit] [Theme.GrowLaw]
    (a : k.Delivers p q s B g F i j t)
    (d : l.Delivers p q s B g F i j t) (c) :
    CommSq ((bareDepot K c).dispatch k B g F i j)
      (P.widen U c g i.data) (Q.widen V c g j.data)
      ((bareDepot K c).dispatch l B g F i j) := by
  obtain ⟨_, x⟩ := a.wall
  obtain ⟨_, y⟩ := d.wall
  have dh := d.board
  have ah : k.Boarded B i _ := ⟨dh.ok, h.links dh.links⟩
  let law := (BareLaw.valid K c).toLaw
  rw [a.eq law ah, d.eq law dh]
  exact (h.emit w v (a.air ah) (d.air dh) c).horiz_comp
    (v.walk x.ground y.ground (a.fits ah x) (d.fits dh y) x.fits y.fits x.le c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
