module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade.FacadeTick
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-! One side of the facade as fair lanes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
open DG Lab Supply PIT _root_.CategoryTheory _root_.Filter Topology

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal}
  {W : Stall v o M} {K : Key} {sat : ℚ}

variable {T : Tile W K} {s : Side}

@[instance_reducible] def lane (l : x.Branch) (n : x.test.Feasible M.C) :
    Chevron.Lane x.test.cone (orthant x.F) where
  V := x.test.venue M.price n
  path := l.route
  ray z := z • rc (qr x.H)
  pay := l.pay M n

/-- One orientation of the facade. -/
def Collects (T : Tile W K) (s : Side) {i : v.Ramp x} (h : v.Linked i o)
    (sat : ℚ) (y : Pod S B) (l : x.Branch) :=
  T.fan.Covered s ∧
    ∀ {vol X inp score}, T.fan.Cashes vol X inp score →
      AllRates h (v.target y sat) l x.H s M K vol inp score X

private lemma assessed {l : x.Branch} {inp score a b amount X}
    (h : ∀ n, Chevron.Receipt (l.primary x.H M n) (l.bill M n)
      (l.showRep M n) X K inp score s a b amount) :
    l.Assessed x.H M K inp score s a b amount X := h

namespace Face

variable {i : v.Ramp x} {h : v.Linked i o} {l : x.Branch}
    {p : Invoice x.P.dir} {g : x.P.desk.Hom v.m.Q.desk}
    (f : Face W h sat y l p g)
    (m : T.Mirrors sat x y) (t : T.Prints s x p g)
    (pl : l.Plumb x.H) (c : M.price.Complete)
include f

include pl c in
lemma ready (n : x.test.Feasible M.C) : ∃ k, (lane l n).Ready k := by
  obtain ⟨k,h⟩ := f.capped n
  refine ⟨k,{
    license := ⟨⟨inferInstance,f.bench n⟩,inferInstance,f.safe⟩
    through := f.through n
    close := pl.access M c n
    capped := h
    tube := ?_
  }⟩
  intro z hz
  simpa [lane,mem_tube,im_smul] using pl.heading.smul hz

include m t

lemma fair (n : x.test.Feasible M.C)
    {a b w F} (e : Asked h (v.target y sat) a b w F) :
    (lane l n).Fair T.fan s a b (F.pre M.C).enh where
  pos := e.pos
  middle := (f.slot n a b w F e).middle
  fare z hz X := ((f.slot n a b w F e).fare z hz X).trans
    (congrFun (m.fare a b hz (m.shift a b)).symm X)
  pay X := ((f.slot n a b w F e).pay X).trans (m.shift_post t X a b (m.shift a b))

include pl c in
lemma collects (can : CanAsk h (v.target y sat)) :
    Collects T s h sat y l := by
  constructor
  · let n := pl.feasible M c
    obtain ⟨_,r⟩ := f.ready pl c n
    refine ⟨_,_,_,_,_,_,r,fun a b ha => ?_⟩
    obtain ⟨_,_,e⟩ := can a b ha
    exact ⟨_,f.fair m t n e⟩
  · intro vol X inp score cash a b w F e
    apply assessed
    intro n
    obtain ⟨_,r⟩ := f.ready pl c n
    have z := cash r (f.fair m t n e)
    exact z

end Face
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
