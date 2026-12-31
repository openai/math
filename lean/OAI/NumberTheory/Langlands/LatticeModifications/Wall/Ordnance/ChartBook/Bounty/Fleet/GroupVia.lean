module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet
public import OAI.NumberTheory.Langlands.BUP.Via

/-! # Comparing group wages via a family -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

open Filter Topology
open Venue (Crew mix pool Purse)

variable {I : Type} {U : UFrame I} {V : I → Venue (orthant σ)}
  {b : A.ChartBook σ} {p : ∀ i, b.Bounty (V i)} {T : Tariff}
variable {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {c : B.ChartBook τ}
  {J : Type} {U' : UFrame J} {W : J → Venue (orthant τ)}
  {q : ∀ j, c.Bounty (W j)}
variable {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

open Catalog (family)

theorem Fleet.delivers [BookLaw] (h : Fleet U p T) (k : Fleet U' q T)
    {e : J → I} {G : ∀ j, (V (e j)).C ⟶ (W j).C} {F}
    (he : Tendsto e U'.f U.f)
    (v : (family U V).bup.Via (family U' W).bup e G F)
    {u : ℝ} (hu : u ≠ 0)
    (d : ∀ᶠ j in U'.f, Delivers r f (p (e j)) (q j) (G j) u) :
    Delivers r f (group U p) (group U' q) F u := by
  intro _ _ _ a t i j _ hs
  have ph := h.crew.stock.inPrint
  have qk := k.crew.stock.inPrint
  exact v.collect ph.valid qk.valid
    ((h.purse a (i.eligible hs)).cash.summable ph)
    ((k.purse t (j.eligible hs)).cash.summable qk)
    he hu tendsto_const_nhds
    (d.mono fun z g => ((G z).collect_eq_iff _ _ hu).mp (g i j hs))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
