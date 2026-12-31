module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Ride

/-!
# The walk square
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

variable {β γ : TempoBand U} {A : S.Patch} {i j : S.Pad U} {g : Face}

private def inter (β γ : TempoBand U) : TempoBand U where
  time t := β.time t ∧ γ.time t
  valid p := β.valid p.1
  mix p q h := ⟨β.mix p.1 q.1 h, γ.mix p.2 q.2 h⟩

omit [Serre.Available] in
private lemma fits (hi : A.Fits β g F i) (hi' : A.Fits γ g F i) :
    A.Fits (inter β γ) g F i :=
  Theme.Farm.retime hi ⟨hi.in_time, hi'.in_time⟩

omit [Serre.Available] in
private lemma ground {x : Years K S} {p : x.Buttons} (a : x.Ground β p s A g F)
    (le : ∀ {t}, γ.time t → β.time t) :
    x.Ground γ p s A g F :=
  have e {d} (h : γ.Over d F) : β.Over d F :=
    ⟨h.toUnder, fun i hi => le (h.all i hi)⟩
  { a with
    can := fun h => a.can (e h)
    age := fun h => a.age (e h) }

theorem Spans.walk [SpanLaw] [DayLaw] [SealLaw] [Lab.BookLaw] [BareLaw] [Theme.GrowLaw]
    (w : P.Spans U r) (a : P.yr.Ground β p s A g F)
    (d : P.wide.Ground γ p s A g F)
    (hi : A.Fits β g F i) (hi' : A.Fits γ g F i)
    (hj : A.Fits β g F j) (hj' : A.Fits γ g F j)
    (le : i.tempo ≤ j.tempo) (c) :
    CommSq ((bareDepot K c).walk P.yr A g F i j)
      (P.widen U c g i.data) (P.widen U c g j.data)
      ((bareDepot K c).walk P.wide A g F i j) :=
  w.ride (β := inter β γ) ((ground a And.left).proud _)
    ((ground d And.right).proud _) (fits hi hi') (fits hj hj') le

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
