module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Next
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Tram.Valid.Travel

/-!
# The ride square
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

open Travel

variable [SpanLaw] [DayLaw] [SealLaw] [Lab.BookLaw]
    (w : P.Spans U r)

include w

lemma Spans.incl {m' : S.Records}
    (a : P.yr.Incl U p s F m m' t)
    (d : P.wide.Incl U p s F m m' t) (c) :
    CommSq ((bareDepot K c).incl U P.yr F m m')
      (P.widen U c F m) (P.widen U c F m') ((bareDepot K c).incl U P.wide F m m') :=
  ⟨(w.next ⟨a.src,d.src⟩ ⟨a.tgt,d.tgt⟩ a.aug
    (a.tgt.gate (bareDepot K c)).admits (d.tgt.gate (bareDepot K c)).admits).symm⟩

lemma Spans.gate
    (a : (bareDepot K c).Gate U P.yr p s F G m)
    (d : (bareDepot K c).Gate U P.wide p s F G m) :
    CommSq ((bareDepot K c).enter U P.yr F G m)
      (P.widen U c F m) (P.widen U c G m) ((bareDepot K c).enter U P.wide F G m) :=
  ⟨(w.next ⟨a.src,d.src⟩ ⟨a.tgt,d.tgt⟩ (.self _ a.le a.slots)
    a.admits d.admits).symm⟩

variable [BareLaw] [Theme.GrowLaw]
    {R : Type*} [Canvas R] [Preorder R] {H : S.Farm U R} {ρ : Face → Face}
    {β : TempoBand U} {i j : Stop U R S.Records}

theorem Spans.ride
    (a : (bareDepot K c).Proud P.yr β p s H ρ)
    (d : (bareDepot K c).Proud P.wide β p s H ρ)
    (hi : (H.zone β).Apt i) (hj : (H.zone β).Apt j) (le : i.tempo ≤ j.tempo) :
    CommSq (H.ride (((bareDepot K c).fleet U P.yr).tram.see ρ) i j)
      (P.widen U c (ρ i.face) i.data) (P.widen U c (ρ j.face) j.data)
      (H.ride (((bareDepot K c).fleet U P.wide).tram.see ρ) i j) := by
  let l := (BareLaw.valid K c).toBasicLaw
  let f := a.tram l
  let g := d.tram l
  rw [Theme.Farm.ride_eq f hi hj le, Theme.Farm.ride_eq g hi hj le]
  refine f.tiled g (fun x => P.widen U c (ρ x.face) x.data) ?_ hi hj le
  intro x y m t
  let z := f.valid.pair_active t.toLink
  let e := f.valid.tgt_active t.toLink
  exact f.travel_sq g t t (P.widen U c (ρ x.face) m) (P.widen U c (ρ x.face) y.data)
    (w.incl (a.incl t.inc₁ t.src.active z) (d.incl t.inc₁ t.src.active z) c)
    (w.incl (a.incl t.inc₂ e z) (d.incl t.inc₂ e z) c)
    (w.gate (a.gate t.tgt e t.tgt.active t.pal) (d.gate t.tgt e t.tgt.active t.pal))

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
