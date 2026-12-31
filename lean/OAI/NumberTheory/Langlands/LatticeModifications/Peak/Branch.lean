module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Defer
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.BUP.Map

/-!
# The face used in specializing readings

A paid unary tester S. Its priced category over any adequate coefficients
gives a refined venue, used on an older palette via deferral. Measure λ here
#1 in different coefficients and #2 before/after the specializations;
compare its readings through specialization. For compatibilities see
`BranchJoint` (`Plumb`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab DG _root_.CategoryTheory Filter Topology

variable {ι σ : Type}

/-- Face data for specializing a given payment. -/
structure Branch (S : Test ι) (L : Lab σ) where
  route : Route σ ι
  pay (M : Metal) (f : S.Feasible M.C) : (S.Rep M.C).Obj → ℂ

namespace Branch

variable {S : Test ι} {L : Lab σ} (b : Branch S L)

abbrev face (M : Metal) (f : S.Feasible M.C) : Venue L :=
  (S.venue M.price f).defer L b.route

def bill (M : Metal) (f : S.Feasible M.C) : (b.face M f).C.Obj → ℂ :=
  (S.venue M.price f).late L b.route (b.pay M f)

def showRep (M : Metal) (f : S.Feasible M.C) : S.Rep M.C ⟶ (b.face M f).C :=
  ((S.venue M.price f).deferCat L b.route).bup.roll (fun _ => 𝟙 _)

variable (H : σ → ℚ)

def primary (M : Metal) (f : S.Feasible M.C) (z : ℂ) :=
  (b.face M f).P.price (z • rc (qr H))

/-- A choice of prices. -/
abbrev Plan := (M : Metal) → (f : S.Feasible M.C) → Price (b.face M f).C.triCat

def Plan.rank (a : b.Plan) (M : Metal) (f : S.Feasible M.C)
    (X : (S.Rep M.C).Obj) (p : ℝ) : ℝ :=
  (a M f).r p ((b.showRep M f).obj X)

/-- Requisite compatibilities for a price, phrased using numerical ranks. -/
structure Fits (a : b.Plan) : Prop where
  display (M N : Metal) : M.price.Complete → N.price.Complete → ∀ F : Enh M.C N.C,
    M.price.Display N.price F.h →
    ∀ f g X p, Plan.rank b a M f X p = Plan.rank b a N g (F.comp X) p
  ul {I : Type} {U : UFrame I} [U.CI] (M : I → Metal) :
    (∀ i, (M i).price.Complete) → ∀ K : BUP U (fun i => (M i).C),
    ∀ h : K.MatchesNow (fun i => (M i).price),
    let N : Metal := { C := K.cat, price := K.nowPrice (fun i => (M i).price) h.priced }
    ∀ (f : ∀ i, S.Feasible (M i).C) (g : S.Feasible K.cat) (X : (S.Rep K.pre).Obj) (p : ℝ),
      Tendsto (fun i => Plan.rank b a (M i) (f i) ((K.eval i).enh.comp X) p) U.f
        (𝓝 (Plan.rank b a N g (K.q.comp X) p))


end Branch
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
