module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CheckoutSample
import OAI.NumberTheory.Langlands.QuotesUtil

/-! # Sampling offers -/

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

open _root_.Filter
open Venue (mix pool Purse)

variable {I : Type} {U : UFrame I} {W : I → Venue (orthant τ)}
  {q' : ∀ k, c.Bounty (W k)}

theorem Fleet.quote {d : A.Quote σ}
    (l : Fleet U q' T) {y} {ay : c.shelf.Active y} (j : d.Leg (c.quote y ay) r f)
    {x} (hx : d.q.dir.Eligible x) :
    Purse U W (Route.ofRat f (orthant σ).base)
      (fun i => (q' i).wage y (j.hom.script x)) where
  eventually := l.isCharge ay (j.eligible hx)
  bound :=
    let ⟨_,_,c⟩ := hx.reach d.healthy.valid (orthant σ).unit_pos
    ⟨_, l.pays.mono fun _ b => b.funds_quote j (orthant σ).unit_pos.nn c⟩

variable {Q : I → _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)}
  {g' : ∀ k, (Q k).seed.Rep (W k).C.Obj}
  {p' : ∀ k, b.Bounty ((Q k).sec n)}
  {F : (P.sec m).C ⟶ (mix U (fun k => (Q k).sec n)).C}
  {G : V.C ⟶ (mix U W).C} {u t : ℝ}

theorem offers_before_sample [BookLaw] [Price.InitialAPI] [SealLaw]
    (a : P.Ready) (z : (P.sec m).Staffed) (v : V.Staffed)
    (l : Fleet U q' T)
    (batch : Scene.Batch U Q n W (.ofRat f) g')
    (fP : (P.sec m).Passport (mix U (fun k => (Q k).sec n)) (.id _) u F)
    (gQ : V.Passport (mix U W) (.id _) t G)
    (fp : Carries p (group U p') F u) (gq : Carries q (group U q') G t)
    (s : P.Sold m V (.ofRat f) g)
    (e : P.CheckAcrossSample m g U Q n W g' F G)
    (h : ∀ᶠ k in U.f, Offers r f (p' k) (q' k) (g' k)) :
    Offers r f p q g := by
  intro _ _ y ay₀ ay i j x hx
  have t₀ := s.tender (q.wage y (j.hom.script x))
  rw [← fp ay₀ (i.eligible hx), ← gq ay (j.eligible hx)]
  rw [← gq ay (j.eligible hx)] at t₀
  change P.Tender _ _ _ _ _ (F.collect u (pool U _ (fun k =>
    (p' k).wage _ (i.hom.script x))))
  rw [e.collect a (v.license batch.safe) batch
    (fun _ hb => (fP.open_quotes hb).shows z.bench batch.source.mix.bench hb hb)
    (fun _ hb => gQ.quotes (batch.safe.maps_closed hb))
    (l.quote j hx) t₀]
  · exact t₀
  · exact h.mono fun _ b => b i j hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
