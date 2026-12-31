module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints

/-! # Duets available at direct entry points -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {b : A.ChartBook σ} {c : B.ChartBook τ}
  {V : Venue (orthant σ)} {W : Venue (orthant τ)}
  {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m : Seal.Mode}

variable {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

theorem Offers.delivers [BookLaw] [SealLaw] {T}
    {p : b.Bounty (P.sec m)} {q : c.Bounty W} {g}
    (h : Offers r f p q g) (ps : P.Ready) (v : (P.sec m).Staffed) (w : W.Staffed)
    (qs : q.Stable T)
    {u F} (z : P.Points m W (.ofRat f) g u F) :
    Delivers r f p q F u := by
  intro _ _ _ _ _ i j _ hs
  have y := qs.through_quote j hs
  exact (z.tender v (w.license j.pass.safe) y).unique ps (w.license j.pass.safe) y (h i j hs)

theorem Delivers.fromBelow {p : b.Bounty V} {q : c.Bounty W} {F u}
    (h : Delivers r f p q F u) (hu : u ≠ 0) (X) :
    b.FromBelow c r f u (p.stamp X) (q.stamp (F.h.obj X)) := by
  intro _ _ _ _ _ i j _ hs
  exact (F.collect_eq_iff_forall _ _ hu).mp (h i j hs) X

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
