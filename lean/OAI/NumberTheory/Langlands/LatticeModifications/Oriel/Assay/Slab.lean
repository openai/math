module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay.Token
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Slab
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gilt

/-! # Horizontal slab for sunny live widths -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


namespace Assay

open Cuisine

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {y : ℚ}
  (k : Assay t U F a m y)
  {p q : Batch (x.machine m).N}
  {w w' : Qty}

def slab : Hold.Slab U (x.lamp m) where
  wide w := Live F a w y
  pay := k.price
  k _ := k.token

omit [Serre.Available] in
lemma swarm {u n c} (h : Swell (x.machine m) (m.station U F) w p u n c) :
    Swarm (m.station U F) w p :=
  h.marked.swarm le_rfl h.white

omit [Serre.Available] in
lemma ore {u n c} (h : Swell (x.machine m) (m.station U F) w p u n c) :
    AtOre (m.station U F) p c :=
  gilt h.marked h.mass

lemma good (live : Live F a w y)
    (near : ∀ᶠ t : ℚ in 𝓝[<] 1, Live F a (t • w) y) :
    k.slab.GoodAt (m.station U F) w where
  here := live
  near := near
  cont := by
    apply (k.continuous.tendsto w).comp
    simpa only [id_eq, one_smul] using
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.smul continuous_const).tendsto (1 : ℚ)) :
        Tendsto (fun t : ℚ => id t • w) (𝓝[<] 1) (𝓝 (id 1 • w)))

  charge l h := (k.token_cost l (swarm h) (ore h)).ge
  sends l h h' le _ := k.token_sends l (swarm h) (swarm h') le
  through h h' _ f iso := k.token_through live (swarm h) (swarm h') (ore h) (ore h') f iso.monic

end Assay
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
