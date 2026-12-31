module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Favor
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride.Kite.Bridle
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride.Kite.Soar
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Isotherm

/-! # Subvention for a ride -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory Cuisine Flight Hold
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}


namespace Rig.Ride

variable {r : Rig t U F a m b s c z d}
  {E : Ac.{0}} [Abel E] [Measured E]
  (o : r.Ride E)
variable [PackLaw] [CastLaw] [Service] [DayLaw] [CanvasLaw]

namespace Kite

variable {o} (k : Kite o)

def favor :
    Favor (C := (x.venue U c F m).C.triCat) r.tabloid.h o.sky k.rider where
  ready := k.ready
  Z := o.purse
  scales := o.purse_scales
  X p := ((x.scene U F m).gen c).obj (k.seed p)
  e p := k.bridle p
  bright p := o.bright _ (k.sunny p)
  move p q f := ⟨k.fly p q f,k.bridle_map p q f,k.soar p q f⟩

lemma pay [Hold.API] [OreLaw] {v} (h : k.rider.Here v)
    {y} (hy : 0 ≤ y)
    (p : r.Weather (k.seed h) y o.q) :
    o.Cheap (k.seed h) hy := by
  obtain ⟨g⟩ := OreLaw.grant r.backed y
  obtain ⟨b,rk⟩ := ranks (k.seed h)
  have eq : k.rider.width v = r.total (k.seed h) o.q := k.width (k.seed h)
  refine k.favor.grants h rk _ g.slab ?_ ?_
  · rw [eq]
    exact g.good p.live p.near
  · intro _ sw
    have live := eq.symm ▸ p.live
    exact ⟨k.bridle_fee h hy p.live g (Assay.swarm sw),
      g.token_cost live (Assay.swarm sw) (Assay.ore sw)⟩

end Kite


theorem subvention [Hold.API] [OreLaw] (w) {y} (hy : 0 ≤ y)
    (p : r.Weather w y o.q) :
    o.Cheap w hy := by
  obtain ⟨k⟩ := o.kite
  have h : k.rider.Here (Kite.seat w) :=
    ⟨w.1.prop,(k.width w).symm ▸ p.sunny⟩
  rw [← k.seed_seat w h] at p ⊢
  exact k.pay h hy p

end Rig.Ride
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
