module
public import OAI.Yamabe.Monopole.Configurations
public import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
public import OAI.Yamabe.Manifolds.Bundle.TensorConnection

namespace OAI

/-! # The combined connection

Gauge and regularity of combined connections are particularly easy since
the projections to the rotation and gauge connections jointly determine
them.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Filter Topology

namespace Yamabe.Monopole
open Yamabe.Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) (D : Connection X SpinGaugeGroup)

/-- Combined connection contains rotation connection. -/
@[simp] theorem push_rot_joinConn : Connection.push SpinGaugeGroup.rot (joinConn α A) = α := by
  unfold Connection.push
  simp only [SpinGaugeGroup.dLie_rot]
  rfl

/-- Combined connection contains gauge connection. -/
@[simp] theorem push_adj_joinConn : Connection.push SpinGaugeGroup.adj (joinConn α A) = A := by
  unfold Connection.push
  simp only [SpinGaugeGroup.dLie_adj]
  rfl

/-- Reconstruction from components. -/
@[simp] theorem joinConn_push : joinConn (Connection.push SpinGaugeGroup.rot D) (Connection.push SpinGaugeGroup.adj D) = D := by
  unfold Connection.push
  simp only [SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]
  rfl

theorem pullW_joinConn {Y : Type} [TopologicalSpace Y] [Space Y]
    {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → X) (s : Set Y) :
    Connection.pullWithin f s (joinConn α A) =
      joinConn (Connection.pullWithin f s α) (Connection.pullWithin f s A) := rfl

@[simp] theorem joinConn_zero : joinConn 0 0 = (0 : Connection X SpinGaugeGroup) := rfl

theorem joinConn_add (α β : Connection X SO4) (A A' : Connection X AdjointGaugeGroup) :
    joinConn (α + β) (A + A') = joinConn α A + joinConn β A' := rfl

/-- The first-order data sees through the double cover. -/
theorem SpinGaugeGroup.dLie_rotAdj :
    (SpinGaugeGroup.rot.prod SpinGaugeGroup.adj).dLie = ContinuousLinearMap.id ℝ (Lie SpinGaugeGroup) := by
  simp only [SmoothGroupHom.dLie_prod, SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]
  rfl

theorem push_rotAdj :
    Connection.push (SpinGaugeGroup.rot.prod SpinGaugeGroup.adj) D = D := by
  unfold Connection.push
  simp only [SpinGaugeGroup.dLie_rotAdj]
  rfl

variable {α A} {β : Connection X SO4} {A' : Connection X AdjointGaugeGroup} {x : X}

theorem joinConn_congr (ha : α x = β x) (hb : A x = A' x) :
    joinConn α A x = joinConn β A' x := by
  rw [joinConn_apply, joinConn_apply, ha, hb]

end Yamabe.Monopole

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X 1] {B C : Bundle X SpinGaugeGroup} {n : ℕ∞} {s : Set X} {x : X}

section gauge
variable {u : X → SpinGaugeGroup}

theorem gaugeWithin_joinConn
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hu : B.SmoothBundleMapWithin C 1 u s x)
    (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) :
    B.gaugeWithin C u (joinConn α A) s x =
      joinConn
        (B.rotationBundle.gaugeWithin C.rotationBundle (SpinGaugeGroup.rot ∘ u) α s)
        (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ u) A s)
        x := by
  refine (congrFun (joinConn_push _) x).symm.trans ?_
  apply joinConn_congr
  · simpa only [push_rot_joinConn, rotationBundle] using (gaugeWithin_push SpinGaugeGroup.rot hx hs hu (joinConn α A)).symm
  · simpa only [push_adj_joinConn, adjointGaugeBundle] using (gaugeWithin_push SpinGaugeGroup.adj hx hs hu (joinConn α A)).symm

theorem potentialWithin_joinConn
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hu : B.SmoothFrameWithin 1 u s x)
    (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) :
    B.potentialWithin u (joinConn α A) s x =
      joinConn
        (B.rotationBundle.potentialWithin (SpinGaugeGroup.rot ∘ u) α s)
        (B.adjointGaugeBundle.potentialWithin (SpinGaugeGroup.adj ∘ u) A s)
        x := by
  refine (congrFun (joinConn_push _) x).symm.trans ?_
  apply joinConn_congr
  · simpa only [push_rot_joinConn, rotationBundle] using (potentialWithin_push SpinGaugeGroup.rot hx hs hu (joinConn α A)).symm
  · simpa only [push_adj_joinConn, adjointGaugeBundle] using (potentialWithin_push SpinGaugeGroup.adj hx hs hu (joinConn α A)).symm

theorem gaugeWithin_joinConn_fixed
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hBC : B.rotationBundle = C.rotationBundle)
    (hu : B.SmoothBundleMapWithin C 1 u s x) (hu' : SpinGaugeGroup.rot ∘ u =ᶠ[𝓝[s] x] 1)
    (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) :
    B.gaugeWithin C u (joinConn α A) s x =
      joinConn α (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ u) A s) x := by
  rw [gaugeWithin_joinConn hx hs hu, hBC]
  refine joinConn_congr ?_ rfl
  rw [gaugeWithin_congr hx hu' rfl, gaugeWithin_one]

theorem gauge_joinConn
    (hu : B.SmoothBundleMap C 1 u)
    (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) :
    B.gauge C u (joinConn α A) =
      joinConn
        (B.rotationBundle.gauge C.rotationBundle (SpinGaugeGroup.rot ∘ u) α)
        (B.adjointGaugeBundle.gauge C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ u) A) :=
  funext fun x => gaugeWithin_joinConn (Set.mem_univ x) uniqueDiffOnLeaves_univ (hu x) α A

theorem gauge_joinConn_fixed
    (hBC : B.rotationBundle = C.rotationBundle) (hu : B.Gauge C 1 u)
    (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) :
    B.gauge C u (joinConn α A) =
      joinConn α (B.adjointGaugeBundle.gauge C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ u) A) :=
  funext fun x => gaugeWithin_joinConn_fixed (Set.mem_univ x) uniqueDiffOnLeaves_univ hBC (hu.smoothBundleMap x)
    (Eventually.of_forall hu.rotationBundle) α A

end gauge

section regularity
variable {α : Connection X SO4} {A : Connection X AdjointGaugeGroup}

theorem smoothConnectionWithin_joinConn_iff (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin 1 s x) :
    B.SmoothConnectionWithin n (joinConn α A) s x ↔ B.rotationBundle.SmoothConnectionWithin n α s x ∧ B.adjointGaugeBundle.SmoothConnectionWithin n A s x := by
  constructor
  · intro h
    exact ⟨push_rot_joinConn α A ▸ h.push SpinGaugeGroup.rot hx hs hB,
      push_adj_joinConn α A ▸ h.push SpinGaugeGroup.adj hx hs hB⟩
  · rintro ⟨hα, hA⟩
    apply (smoothConnectionWithin_push_iff (SpinGaugeGroup.rot.prod SpinGaugeGroup.adj) ?_ hx hs hB).mp
    · rw [push_rotAdj]
      change (B.rotationBundle.prod B.adjointGaugeBundle).SmoothConnectionWithin n (Connection.prod α A) s x
      exact hα.prod hA hx hs hB.rotationBundle hB.adjointGaugeBundle
    · rw [SpinGaugeGroup.dLie_rotAdj]
      exact ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl⟩

theorem smoothConnectionAt_joinConn_iff (hB : B.RegularAt 1 x) :
    B.SmoothConnectionAt n (joinConn α A) x ↔ B.rotationBundle.SmoothConnectionAt n α x ∧ B.adjointGaugeBundle.SmoothConnectionAt n A x :=
  smoothConnectionWithin_joinConn_iff (Set.mem_univ x) uniqueDiffOnLeaves_univ hB

theorem smoothConnectionOn_joinConn_iff (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn 1 s) :
    B.SmoothConnectionOn n (joinConn α A) s ↔ B.rotationBundle.SmoothConnectionOn n α s ∧ B.adjointGaugeBundle.SmoothConnectionOn n A s := by
  simp only [SmoothConnectionOn, ← forall_and]
  exact forall_congr' fun x => forall_congr' fun hx => smoothConnectionWithin_joinConn_iff hx hs (hB x hx)

theorem smoothConnection_joinConn_iff (hB : B.Regular 1) :
    B.SmoothConnection n (joinConn α A) ↔ B.rotationBundle.SmoothConnection n α ∧ B.adjointGaugeBundle.SmoothConnection n A := by
  simp only [SmoothConnection, ← forall_and]
  exact forall_congr' fun x => smoothConnectionAt_joinConn_iff (hB x)

@[jet, aos] theorem SmoothConnectionWithin.joinConn (hα : B.rotationBundle.SmoothConnectionWithin n α s x) (hA : B.adjointGaugeBundle.SmoothConnectionWithin n A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 1 s x) :
    B.SmoothConnectionWithin n (joinConn α A) s x :=
  (smoothConnectionWithin_joinConn_iff hx hs hB).mpr ⟨hα, hA⟩

end regularity

end Yamabe.Manifolds.Bundle

end

end OAI
