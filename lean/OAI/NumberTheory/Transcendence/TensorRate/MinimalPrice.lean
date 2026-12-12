module

public import OAI.NumberTheory.Transcendence.TensorRate.PlaneCompactness
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-!
# Minimal plane prices

For the compactness claims in the manuscript too, we choose a
minimal **homogeneous** plane and shrink to show actual minimality.
Building closely on Cube.Plane (adapt their minimal proof to produce
also a chain lemma), where a minimal plane was chosen first.
Key prior result: existence of a modular plane, as supplied by
TensorPrice (and identified as precisely modular in this project).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open Set Filter Topology
open scoped Classical

namespace MinimalPlane

variable (K : Type) [Field K]

lemma nonempty [Laws] [Recession] [NumberField K] :
    (PlaneCones K).Nonempty := by
  obtain ⟨p,h⟩ := Laws.plane K
  obtain ⟨q,d,c,_⟩ := Recession.down p h
  exact ⟨q,d,c⟩

lemma compact : IsCompact (PlaneCones K) := by
  refine (Price.compact dist).of_isClosed_subset ?_ (fun p hp a b => by rw [hp.1])
  rw [PlaneCones,ofPred_and]
  refine (isClosed_eq (continuous_pi fun a =>
    continuous_pi fun b => Price.continuous_d a b) continuous_const).inter ?_
  simp only [ConeRates,ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter fun _ =>
    isClosed_eq (Price.continuous_eval _) (continuous_const.mul (Price.continuous_eval _))))

@[implicit_reducible] def order : PartialOrder (Price K Plane) :=
  PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective

end MinimalPlane

public theorem PlaneCompactness.of_prerequisites [Laws] [Recession] : PlaneCompactness where
  nonempty K _ _ := MinimalPlane.nonempty K
  compact := MinimalPlane.compact
  closed _ _ := Price.closed
  extend σ p := by
    obtain ⟨q,h⟩ := extend_field σ p
    refine ⟨q,h,extended_d σ _ _ h,fun _ => ?_⟩
    rw [Price.width,Price.width,← h,← Raw.base_obj,Raw.base_label]
  chain K _ _ c hc hc' := by
    let := MinimalPlane.order K
    change IsChain (· ≤ ·) c at hc'
    rcases c.eq_empty_or_nonempty with rfl|hne
    · simpa [Set.Nonempty] using (MinimalPlane.nonempty K)
    have := hne.coe_sort
    have := hc'.directedOn.isDirectedOrder
    obtain ⟨p, hp, hp'⟩ := (MinimalPlane.compact K).exists_mapClusterPt (f := atTop) (u := Subtype.val)
      (le_principal_iff.mpr (mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2))
    refine ⟨p,hp,fun z hz x => ?_⟩
    exact (isClosed_le (Price.continuous_eval x) (continuous_const (y := z x))).mem_of_mapClusterPt hp'
      ((eventually_ge_atTop (⟨z,hz⟩ : c)).mono fun _ g => g x)

public theorem Planar.of_prerequisites [PlaneCompactness] [Recession] : Planar where
  plane K _ _ := by
    let := MinimalPlane.order K
    obtain ⟨p,h⟩ := zorn_le₀ (PlaneCones K) (PlaneCompactness.chain K)
    refine ⟨p,h.prop.1,h.prop.2,fun s d le => ?_⟩
    obtain ⟨q,dq,cq,k,_⟩ := Recession.down s d
    change p ≤ s at le
    change s ≤ q at k
    exact le_antisymm (k.trans (h.2 ⟨dq,cq⟩ (le.trans k))) le

end OAI.NumberTheory.Transcendence.TensorRate
