module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# When do the wages pay?

To establish polynomial interoperability after moving earlier
objects to the joint venue it helps to separate the objectwise
wages; one can compose fixed-venue transports with a palette change,
using factorization of legs. Later the scaleGloss trick of `ScaleTravel`
will expand these to full measurements.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
open _root_.CategoryTheory DG Lab _root_.Filter Topology

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]
  {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {b : A.ChartBook σ} {c : B.ChartBook τ}
  {V : Venue (orthant σ)} {W : Venue (orthant τ)}

/-- Transfer wages on one client. -/
def PaysToward (r : A.Call → B.Call → Prop)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (p : b.Bounty V) (q : c.Bounty W)
    (k : ℝ) (X : V.C.Obj) (Y : ℕ → W.C.Obj) :=
  Duet r f p q fun w z =>
    Tendsto (fun n => w (Y n)) UFrame.omega.f (𝓝 ((k : ℂ) • z X))

variable {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m : Seal.Mode} {T : Tariff}
    {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {p : b.Bounty V} {q : c.Bounty W} {k : ℝ}

lemma Delivers.paysToward (u : q.Stable T) (k₀ : k ≠ 0)
    {F} (h : Delivers r f p q F k)
    {X Y} (iso : F.obj X ≅ Y) :
    PaysToward r f p q k X (fun _ => Y) := by
  intro _ _ _ _ y i j _ e
  rw [← h i j e,DMap.collect_apply,Complex.coe_smul,smul_inv_smul₀ k₀,
    (u.isCharge y (j.eligible e)).iso iso]
  exact tendsto_const_nhds

lemma Offers.paysToward [BookLaw] [SealLaw] (a : P.Ready) (z : (P.sec m).Staffed)
    (l : W.License (orthant σ) (.ofRat f)) (u : q.Stable T)
    {p : b.Bounty (P.sec m)} {g} (h : Offers r f p q g)
    {X Y} (t : P.Vehicle m W (.ofRat f) g k X Y) :
    PaysToward r f p q k X Y := by
  intro _ _ _ _ _ i j _ e
  exact t.tender l z a (h i j e) (u.through_quote j e)

/-- Factorization via a smaller view of the wider book. -/
def Via (d : B.ChartBook σ) (c : B.ChartBook τ) (r : A.Call → B.Call → Prop)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) :=
  ∀ ⦃x : A.Quote σ⦄ ⦃y⦄ ⦃g : c.shelf.Active y⦄ (j : x.Leg (c.quote y g) r f),
    ∃ z, ∃ w : d.shelf.Active z,
    ∃ i : x.Leg (d.quote z w) r LinearMap.id,
    ∃ l : (d.quote z w).Leg (c.quote y g) Eq f,
      j.hom = l.hom.comp i.hom

lemma PaysToward.widen {d : B.ChartBook σ} {Z : Venue (orthant σ)} {m : d.Bounty Z}
    {X M Y} (a : PaysToward r LinearMap.id p m k X (fun _ => M))
    (w : PaysToward Eq f m q 1 M Y)
    (v : Via d c r f) :
    PaysToward r f p q k X Y := by
  intro _ _ _ _ _ i j _ e
  obtain ⟨z,g,i',j',e'⟩ := v j
  have h : (Quote.Leg.refl (d.quote z g)).hom = .id _ := Counter.Map.deskHom_id g.healthy
  have t := w (.refl _) j' (i'.eligible e)
  rw [h,Desk.Hom.script_id,Complex.ofReal_one,one_smul,
    tendsto_nhds_unique tendsto_const_nhds (a i i' e)] at t
  rwa [e',Desk.Hom.script_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
