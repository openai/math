module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aligned
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Send
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires

/-!
# Horizontality of widening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} [Serre.Available.{0}]

/-- Horizontality for widening; also see `Spans.sendOff`. -/
structure Shelf (P : PairYears K S) (U : UFrame I) (c : Seal.Mode) (r : ℝ) : Prop where
  passport {p s F m} : P.Both U p s F m →
    (P.yr.venue U c F m).Passport (P.wide.venue U c F m) (.id _) r (P.widen U c F m)
  incl {p s F m n t} : P.yr.Incl U p s F m n t → P.wide.Incl U p s F m n t →
    CommSq ((bareDepot K c).incl U P.yr F m n)
      (P.widen U c F m) (P.widen U c F n)
      ((bareDepot K c).incl U P.wide F m n)
  gate {p s F G m} : (bareDepot K c).Gate U P.yr p s F G m →
    (bareDepot K c).Gate U P.wide p s F G m →
    CommSq ((bareDepot K c).enter U P.yr F G m)
      (P.widen U c F m) (P.widen U c G m)
      ((bareDepot K c).enter U P.wide F G m)
  walk {p s β γ A g F i j} : P.yr.Ground (U := U) β p s A g F →
    P.wide.Ground (U := U) γ p s A g F →
    A.Fits β g F i → A.Fits γ g F i →
    A.Fits β g F j → A.Fits γ g F j → i.tempo ≤ j.tempo →
    CommSq ((bareDepot K c).walk P.yr A g F i j)
      (P.widen U c g i.data) (P.widen U c g j.data)
      ((bareDepot K c).walk P.wide A g F i j)
  echo {J : Type} {V : UFrame J} {f : V.Reindex U} {p s F m} :
    P.yr.Again f p s F m → P.wide.Again f p s F m →
    CommSq ((bareDepot K c).echo P.yr f F m)
      (P.widen U c F m) ((P.pull f).widen V c F (m.pull f))
      ((bareDepot K c).echo P.wide f F m)
  scan {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {π : (W.bind Z).Reindex U} {p s F m} :
    P.yr.Choir π p s F m → P.wide.Choir π p s F m →
    CommSq ((bareDepot K c).scan P.yr π F m)
      (P.widen U c F m) (P.widenSend c π F m)
      ((bareDepot K c).scan P.wide π F m)
  send {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {π : (W.bind Z).Reindex U} {p s F m} :
    P.yr.Choir π p s F m → P.wide.Choir π p s F m →
    (P.yr.repeatBook π F m c).book.Passport (P.wide.repeatBook π F m c).book (.id _) r
      (P.widenSend c π F m)
  emit {J : Type} {V : UFrame J} {T : Theme J} {Q : PairYears K T} {b : U.Branch V}
      {k : Shift P.yr b Q.yr} {l : Shift P.wide b Q.wide} {p q s F m n t} :
    Q.Spans V r → P.Aligned Q k l →
    k.Air p q s F m n t → l.Air p q s F m n t →
    CommSq ((bareDepot K c).emit k F m n)
      (P.widen U c F m) (Q.widen V c F n)
      ((bareDepot K c).emit l F m n)
  dispatch {J : Type} {V : UFrame J} {T : Theme J} {Q : PairYears K T} {b : U.Branch V}
      {k : Shift P.yr b Q.yr} {l : Shift P.wide b Q.wide} {p q s B g F i j t} :
    Q.Spans V r → P.Aligned Q k l →
    k.Delivers p q s B g F i j t → l.Delivers p q s B g F i j t →
    CommSq ((bareDepot K c).dispatch k B g F i j)
      (P.widen U c g i.data) (Q.widen V c g j.data)
      ((bareDepot K c).dispatch l B g F i j)

class HorizontalLaw : Prop where
  shelf [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
      {P : PairYears K S} {U : UFrame I} {r : ℝ} :
    P.Spans U r → ∀ c, P.Shelf U c r

variable {P : PairYears K S} {U : UFrame I} {r t : ℝ}
    {J : Type} {V : UFrame J} {T : Theme J} {Q : PairYears K T} {b : U.Branch V}
    {k : Shift P.yr b Q.yr} {l : Shift P.wide b Q.wide}
    {p : P.yr.Buttons} {q : Q.yr.Buttons} {s : ℕ → ℕ} {F : Face} [HorizontalLaw]

lemma Spans.shelf (w : P.Spans U r) (c) : P.Shelf U c r :=
  HorizontalLaw.shelf w c

theorem Spans.sendOff
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex V} {B : T.Patch} {g : Face}
    {i : S.Pad U} {j : T.Pad V}
    (w : P.Spans U r) (v : Q.Spans V r)
    (h : P.Aligned Q k l)
    (a : k.Fires p q s B π g F i j t)
    (d : l.Fires p q s B π g F i j t)
    (c) :
    CommSq ((bareDepot K c).sendOff k B π g F i j)
      (P.widen U c g i.data) (Q.widenSend c π g j.data)
      ((bareDepot K c).sendOff l B π g F i j) :=
  ((w.shelf c).dispatch v h a.delivers d.delivers).horiz_comp
    ((v.shelf c).scan a.choir d.choir)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
