module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Checkout
import OAI.NumberTheory.Langlands.QuotesUtil

/-! # An offer one step earlier -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]
  {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {b : A.ChartBook σ} {c : B.ChartBook τ}
  {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {V : Venue (orthant τ)}
  {m n : Seal.Mode}
  {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
  {p : b.Bounty (P.sec m)} {q : c.Bounty V}
  {g : P.seed.Rep V.C.Obj} {T : Tariff}

variable {Q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {W : Venue (orthant τ)}
  {g' : Q.seed.Rep W.C.Obj} {p' : b.Bounty (Q.sec n)} {q' : c.Bounty W}
  {F : (P.sec m).C ⟶ (Q.sec n).C} {G : V.C ⟶ W.C} {u t : ℝ}

theorem Offers.before [BookLaw] [Price.InitialAPI] [SealLaw]
    (a : P.Ready) (z : (P.sec m).Staffed) (z' : (Q.sec n).Staffed)
    (v : V.Staffed) (w : W.Staffed) (k : q'.Stable T)
    (fP : (P.sec m).Passport (Q.sec n) (.id _) u F)
    (gQ : V.Passport W (.id _) t G)
    (fp : Carries p p' F u) (gq : Carries q q' G t)
    (s : P.Sold m V (.ofRat f) g)
    (e : P.CheckAcross m g Q n g' F G)
    (h : Offers r f p' q' g') :
    Offers r f p q g := by
  intro _ _ y ay₀ ay i j x hx
  have hy := j.pass.safe
  have t₀ := s.tender (q.wage y (j.hom.script x))
  rw [← fp ay₀ (i.eligible hx), ← gq ay (j.eligible hx)]
  rw [← gq ay (j.eligible hx)] at t₀
  rw [e.collect a (v.license hy) (w.license hy)
    (fun _ hb => (fP.open_quotes hb).shows z.bench z'.bench hb hb)
    (fun _ hb => gQ.quotes (hy.maps_closed hb))
    (k.through_quote j hx) t₀ (h i j hx)]
  exact t₀

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
