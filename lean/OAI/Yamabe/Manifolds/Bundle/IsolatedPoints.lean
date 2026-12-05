module

public import OAI.Yamabe.Manifolds.Bundle.Connection
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-! Smoothness iff slice smoothness at an isolated parameter. -/

public section

namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {x : X}
  {n : ℕ∞} {G : Type*} [Group G] [TopologicalSpace G] [Space G]

theorem eventually_iff_slice {t : T} {s : Set (T × X)} {p : T × X → Prop}
    (ht : IsOpen ({t} : Set T)) :
    (∀ᶠ y in 𝓝[s] (t, x), p y) ↔ (∀ᶠ y in 𝓝[Prod.mk t ⁻¹' s] x, p (t, y)) := by
  rw [nhdsWithin, nhds_prod_eq, (isOpen_singleton_iff_nhds_eq_pure _).mp ht, pure_prod,
    ← Filter.push_pull, comap_principal]
  rfl

variable [Space X]

section
variable [Space T] {t : T} {s : Set (T × X)}
  {Y : Type*} [TopologicalSpace Y] [Space Y] {f : T × X → Y}

theorem smoothWithin_iff_slice (ht : IsOpen ({t} : Set T)) :
    SmoothWithin n f s (t, x) ↔ SmoothWithin n (f ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  refine ⟨fun h => h.comp (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h), fun h => ?_⟩
  have hs : ∀ᶠ y in 𝓝[s] (t, x), y.2 ∈ Prod.mk t ⁻¹' s :=
    (eventually_iff_slice ht).mpr eventually_mem_nhdsWithin
  refine (h.comp' smoothWithin_snd hs).congr_of_eventuallyEq_insert ?_
  exact (eventually_iff_slice ht).mpr (.of_forall fun _ => rfl)

theorem smoothAt_iff_slice (ht : IsOpen ({t} : Set T)) :
    SmoothAt n f (t, x) ↔ SmoothAt n (f ∘ Prod.mk t) x :=
  smoothWithin_iff_slice ht

namespace Bundle
variable {P Q : Bundle (T × X) G} {k : T × X → G}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : VectorBundle (T × X) V} {v : T × X → V}

theorem smoothFrameWithin_iff_slice (ht : IsOpen ({t} : Set T)) :
    P.SmoothFrameWithin n k s (t, x) ↔
      (P.pull (Prod.mk t)).SmoothFrameWithin n (k ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x :=
  smoothWithin_iff_slice ht

theorem smoothFrameAt_iff_slice (ht : IsOpen ({t} : Set T)) :
    P.SmoothFrameAt n k (t, x) ↔
      (P.pull (Prod.mk t)).SmoothFrameAt n (k ∘ Prod.mk t) x :=
  smoothAt_iff_slice ht

theorem smoothBundleMapWithin_iff_slice (ht : IsOpen ({t} : Set T)) :
    P.SmoothBundleMapWithin Q n k s (t, x) ↔
      (P.pull (Prod.mk t)).SmoothBundleMapWithin (Q.pull (Prod.mk t)) n (k ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x :=
  smoothWithin_iff_slice ht

theorem smoothBundleMapAt_iff_slice (ht : IsOpen ({t} : Set T)) :
    P.SmoothBundleMapAt Q n k (t, x) ↔
      (P.pull (Prod.mk t)).SmoothBundleMapAt (Q.pull (Prod.mk t)) n (k ∘ Prod.mk t) x :=
  smoothAt_iff_slice ht

theorem smoothSectionWithin_iff_slice (ht : IsOpen ({t} : Set T)) :
    B.SmoothSectionWithin n v s (t, x) ↔
      (B.pull (Prod.mk t)).SmoothSectionWithin n (v ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x :=
  smoothWithin_iff_slice ht

theorem smoothSectionAt_iff_slice (ht : IsOpen ({t} : Set T)) :
    B.SmoothSectionAt n v (t, x) ↔
      (B.pull (Prod.mk t)).SmoothSectionAt n (v ∘ Prod.mk t) x :=
  smoothAt_iff_slice ht

theorem regularWithin_iff_slice (ht : IsOpen ({t} : Set T)) :
    P.RegularWithin n s (t, x) ↔ (P.pull (Prod.mk t)).RegularWithin n (Prod.mk t ⁻¹' s) x := by
  unfold RegularWithin
  rw [eventually_iff_slice ht]
  refine and_congr .rfl (eventually_congr (.of_forall fun y => and_congr .rfl ?_))
  rw [smoothFrameWithin_iff_slice ht, show Prod.mk t ⁻¹' insert (t, x) s = insert x (Prod.mk t ⁻¹' s) by
    ext; simp]
  rfl

theorem regularAt_iff_slice (ht : IsOpen ({t} : Set T)) :
    P.RegularAt n (t, x) ↔ (P.pull (Prod.mk t)).RegularAt n x :=
  regularWithin_iff_slice ht

end Bundle
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E] [LieGroup G]
  {t : Param T} {s : Set (Param T × X)}
  {P : Bundle (Param T × X) G} {A : Connection (Param T × X) G}

theorem Bundle.smoothConnectionWithin_iff_slice (ht : IsOpen ({t} : Set (Param T))) :
    P.SmoothConnectionWithin n A s (t, x) ↔
      (P.pull (Prod.mk t)).SmoothConnectionWithin n (A ∘ Prod.mk t) (Prod.mk t ⁻¹' s) x := by
  rw [smoothConnectionWithin_slice_iff]
  exact smoothWithin_iff_slice ht

theorem Bundle.smoothConnectionAt_iff_slice (ht : IsOpen ({t} : Set (Param T))) :
    P.SmoothConnectionAt n A (t, x) ↔ (P.pull (Prod.mk t)).SmoothConnectionAt n (A ∘ Prod.mk t) x :=
  Bundle.smoothConnectionWithin_iff_slice ht

end Yamabe.Manifolds

end

end OAI
