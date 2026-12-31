module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pan
public import OAI.NumberTheory.Langlands.LatticeModifications.Cinema
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Film
open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm


lemma via_rune {σ : Type} [Finite σ] {P : ℕ → MvPolynomial σ ℂ}
    {D} (d : ∀ n, (P n).totalDegree ≤ D) {q}
    (h : ∀ l, Tendsto (fun n => runeAt 0 l (P n)) UFrame.omega.f (𝓝 (runeAt 0 l q))) :
    Tendsto P UFrame.omega.f (𝓝 q) := by
  have e : spool D (fun l => runeAt 0 l q) = q := rune_ext (rune_spool (.of_forall d) h)
  rw [← e]
  exact tendsto_spool (.of_forall d) h

end Film

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

variable {R' : Roster} {T : Wall.Shape R'} {B : Ordnance T}
    {τ : Type} [Finite τ] {d : B.ChartBook τ}
    {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {k : ℝ}


namespace Wall.Ordnance.ChartBook.Stand.Cinema
variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {Q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant τ)}
    {m n : Seal.Mode} {d₁ d₂ : ℕ}
    {a : b.Stand P} {c : d.Stand Q}
    (h : a.Cinema m d₁) (v : c.Cinema n d₂)
    {g : P.seed.Rep (Q.sec n).C.Obj}
    (offers : (a.bounty m).Offers r f (c.bounty n) g)
include h v offers

/-- Watching through a price transition. The ticket depends on
neither the object nor the rig nor the script; once issued this works on
any representatives, for each measurement simultaneously. -/
theorem pan
    (sf : (Route.ofRat f).Safe (orthant σ) (orthant τ))
    {X Y} (trip : P.Vehicle m (Q.sec n) (.ofRat f) g k X Y) :
    Matinee.Pan r f k (a.matinee m d₁ X) (fun i => c.matinee n d₂ (Y i)) := by
  have license : (Q.sec n).License (orthant σ) (.ofRat f) :=
    ⟨v.staffed,inferInstance,sf⟩
  intro p I J si sj i j s e
  apply via_rune (D := d₂) (fun _ => (watch_degree ..).trans (Film.degree _ _))
  intro l
  rw [map_smul,(h.matinee_valid X).reflects si (i.eligible e)]
  have u : p.q.dir.Eligible (p.q.dir.scaleGloss l s) := e.scaleGloss p.healthy.valid l
  have t := trip.tender license h.staffed h.ready (offers i j u)
    (v.pays.through_quote j u)
  rw [i.pass.scaleGloss,j.pass.scaleGloss,Route.ofRat_id,
    show l.map (Route.id _).vec = l from List.map_id l] at t
  refine t.congr' (.of_forall fun w => ?_)
  dsimp only
  rw [runeAt_watch,map_zero]
  exact ((v.matinee_valid (Y w)).reflects sj (j.eligible e) (l.map (Route.ofRat f).vec)).symm

end Wall.Ordnance.ChartBook.Stand.Cinema
end OAI.NumberTheory.Langlands.LatticeModifications
