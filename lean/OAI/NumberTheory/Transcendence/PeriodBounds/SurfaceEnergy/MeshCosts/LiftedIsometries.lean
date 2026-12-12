module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitInequalities
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Lifting isometries in UL

Includes adaptations from Schanuel: lift in Schanuel.Broadcast.Ultralimit
and wMap in Schanuel.CAT.LimitCenters. See also credits there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}
  {a : ∀ i, X i → X i} {b : UL U o → UL U o}

def Carries (a : ∀ i, X i → X i) (b : UL U o → UL U o) : Prop :=
  ∀ x y, UL.Lim x y → UL.Lim (fun i => a i (x i)) (b y)

lemma Carries.isometry (h : Carries a b) (ha : ∀ i, Isometry (a i)) : Isometry b := by
  refine Isometry.of_dist_eq fun x y => ?_
  apply tendsto_nhds_unique ((h _ x x.lim_rep).dist (h _ y y.lim_rep))
  simpa only [fun i => (ha i).dist_eq] using x.lim_rep.dist y.lim_rep

lemma carry (ha : ∀ i, Isometry (a i)) (ho : UL.Near U (fun i => a i (o i)) o) :
    ∃ b : UL U o → UL U o, Carries a b := by
  have n (y : UL U o) : UL.Near U (fun i => a i (y.rep i)) o := by
    obtain ⟨C,hC⟩ := y.lim_rep.bounded
    exact UL.Near.trans ⟨C,hC.mono fun i hi => ((ha i).dist_eq ..).le.trans hi⟩ ho
  exact ⟨fun y => (n y).pt, fun x y hx => (n y).lim_pt.congr_dist
    (((y.lim_rep.eq_iff hx).mp rfl).congr fun i => ((ha i).dist_eq ..).symm)⟩

lemma Carries.wmap [∀ i, Space (X i)] [∀ i, WSpace (X i)] [WSpace (UL U o)]
    (h : Carries a b) (ha : ∀ i, WMap (a i)) (hc : Continuous b)
    (up : SurfacesUp U o) (hu : Agrees U o) : WMap b := by
  refine ⟨hc, fun f g hfg => ?_⟩
  obtain ⟨A,hA⟩ := up.lift f
  let B (i) : C(Circle, X i) := ⟨_, (ha i).continuous.comp (A i).continuous⟩
  have hB : UL.LimC (fun i => B i) g := by
    intro s t ht
    rw [← hfg]
    exact h _ _ (hA ht)
  exact ((h _ _ (hu hA)).congr
    (.of_forall fun i => (ha i).map (A i) (B i) (fun _ => rfl))).unique (hu hB)

lemma to_action {G : Type*} [Group G] {Y : Type*} [MetricSpace Y]
    (r : G → Y → Y) (hi : ∀ g, Isometry (r g)) (one : ∀ y, r 1 y = y)
    (mul : ∀ g h y, r (g*h) y = r g (r h y)) :
    ∃ ψ : G →* (Y ≃ᵢ Y), ∀ g y, ψ g y = r g y := by
  let : MulAction G Y := { smul := r, one_smul := one, mul_smul := mul }
  have : IsIsometricSMul G Y := ⟨hi⟩
  exact ⟨{
    toFun := IsometryEquiv.constSMul
    map_one' := IsometryEquiv.ext one
    map_mul' g h := IsometryEquiv.ext (mul g h)
  }, fun _ _ => rfl⟩

lemma action {G : Type} [Group G] (ρ : ∀ i, G →* (X i ≃ᵢ X i))
    (hb : ∀ γ, UL.Near U (fun i => ρ i γ (o i)) o) :
    ∃ ψ : G →* (UL U o ≃ᵢ UL U o), Induces ρ ψ := by
  choose r h using fun g => carry (fun i => (ρ i g).isometry) (hb g)
  obtain ⟨ψ,hψ⟩ := to_action r (fun g => (h g).isometry fun i => (ρ i g).isometry)
    (fun y => (h 1 _ _ y.lim_rep).unique (by simpa using y.lim_rep))
    (fun g s y => (h (g*s) _ _ y.lim_rep).unique (by simpa using h g _ _ (h s _ _ y.lim_rep)))
  exact ⟨ψ,fun g x y hy => hψ g y ▸ h g x y hy⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
