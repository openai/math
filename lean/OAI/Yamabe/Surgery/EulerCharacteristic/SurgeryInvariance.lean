module

public import OAI.Yamabe.Surgery.TorusSurgery.OperationConnected
public import OAI.Yamabe.Surgery.EulerCharacteristic.HomologicalFormula
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace OAI

/-!
# Euler characteristic under torus surgery

A tube (open disk × torus) and its punctured version each have finite
(rational) homology and Euler characteristic zero. Mayer-Vietoris then equates the
closed manifold Euler characteristic-value statement to the Euler characteristic-value statement on the
open exterior. This works on both sides; the marking transports the statement
on the exterior.
-/

set_option autoImplicit false

public section

namespace Yamabe.Surgery.EulerCharacteristic

open Set Function Metric Topology TopologicalSpace AlgebraicTopology.AugmentedSingular

variable {X Z E : Type} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s a : Set Z} {v : ℤ}

local notation "T" => UnitAddCircle × UnitAddCircle

/-- Zone and punctured zone both have value zero. -/
lemma cylinder (g : Z ≃ₜ E × (T)) (h : a ⊆ s) {r : ℝ}
    (hs : ∀ z, z ∈ s ↔ ‖(g z).1‖ < r)
    (ha : ∀ z, z ∈ a ↔ (g z).1 = 0) :
    HasEulerCharacteristic ℚ s 0 ∧ HasEulerCharacteristic ℚ ↥(s \ a) 0 := by
  let b := ball (0 : E) r
  have hr : 0 < r := by
    obtain ⟨z, hz⟩ := g.surjective (0,0)
    have t := (hs z).mp (h ((ha z).mpr (by rw [hz])))
    exact (norm_nonneg _).trans_lt t
  obtain ⟨f⟩ : Nonempty (E ≃ₜ b) := by
    have hq := (OpenPartialHomeomorph.univBall (E := E) (0 : E) r).toHomeomorphSourceTarget
    rw [OpenPartialHomeomorph.univBall_source,
        OpenPartialHomeomorph.univBall_target _ hr] at hq
    exact ⟨(Homeomorph.Set.univ E).symm.trans hq⟩
  have transfer {s' : Set Z} {c : Set E} {n : ℤ} (hc : EulerFactor ℚ c n)
      (eq : ∀ z, z ∈ s' ↔ (g z).1 ∈ c) : HasEulerCharacteristic ℚ s' 0 := by
    let i : s' ≃ₜ ↥(c ×ˢ (univ : Set (T))) :=
      g.subtype (fun z => (eq z).trans
        ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩)
    rw [← mul_zero n]
    exact HasEulerCharacteristic.homeomorph (i.trans (EulerFactor.subtypeProdHomeomorph _ _)).symm (hc.product_left EulerValuation.torus.value)
  have eq (z) : z ∈ s ↔ (g z).1 ∈ b := (hs z).trans mem_ball_zero_iff.symm
  exact ⟨transfer (EulerFactor.homeomorph f EulerFactor.contractible) eq,
    transfer (puncture f (mem_ball_self hr))
      (fun z => and_congr (eq z) (not_congr (ha z)))⟩

lemma chart_value {f : Z → X} (hf : IsEmbedding (s.domRestrict f))
    (h : HasEulerCharacteristic ℚ s v) : HasEulerCharacteristic ℚ ↥(f '' s) v := by
  rw [← range_domRestrict]
  exact HasEulerCharacteristic.homeomorph hf.toHomeomorph h

lemma core_closed [T2Space X] {f : Z → X} (hf : IsOpenEmbedding (s.domRestrict f))
    (ha : IsCompact a) (h : a ⊆ s) : IsClosed (f '' a) :=
  (ha.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.mpr hf.continuous).mono h)).isClosed

lemma exterior_iff [T2Space X] {f : Z → X} (hf : IsOpenEmbedding (s.domRestrict f))
    (ha : IsCompact a) (h : a ⊆ s)
    (hz : HasEulerCharacteristic ℚ s 0 ∧ HasEulerCharacteristic ℚ ↥(s \ a) 0) :
    HasEulerCharacteristic ℚ X v ↔ HasEulerCharacteristic ℚ ↥(f '' a)ᶜ v := by
  have hi : InjOn f s :=
    fun x hx y hy he => congr_arg Subtype.val (hf.injective
      (show (s.domRestrict f) ⟨x, hx⟩ = (s.domRestrict f) ⟨y, hy⟩ from he))
  have ho : IsOpen (f '' s) := by
    rw [← range_domRestrict]
    exact hf.isOpen_range
  have hc : univ ⊆ interior (f '' a)ᶜ ∪ interior (f '' s) := by
    rw [(core_closed hf ha h).isOpen_compl.interior_eq, ho.interior_eq]
    intro x _
    by_cases hx : x ∈ f '' a
    · exact Or.inr (image_mono h hx)
    exact Or.inl hx
  have vs := chart_value hf.isEmbedding hz.1
  have vint : HasEulerCharacteristic ℚ ↥((f '' a)ᶜ ∩ (f '' s)) 0 := by
    have he : f '' (s \ a) = (f '' a)ᶜ ∩ (f '' s) := by
      rw [hi.image_sdiff, inter_eq_right.mpr h, inter_comm]
      rfl
    rw [← he]
    exact chart_value
      (hf.isEmbedding.comp (IsEmbedding.inclusion (sdiff_subset (s := s) (t := a)))) hz.2
  constructor
  · intro hx
    simpa using HasEulerCharacteristic.left_of_cover hc vs vint hx
  · intro hx
    simpa using HasEulerCharacteristic.open_cover hc hx vs vint

open Manifolds

variable [Space X] [Space Z]

lemma embed (hs : IsOpen s) {f : Z → X} (hi : InjOn f s)
    (hl : ∀ z ∈ s, LocalDiffeomorphismAt ⊤ f z) : IsOpenEmbedding (s.domRestrict f) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuousOn_iff_continuous_domRestrict.mp fun z hz =>
      (TorusSurgery.localDiffeomorphismAt_continuous (hl z hz)).continuousWithinAt
  · exact injOn_iff_injective.mp hi
  intro u hu
  change IsOpen ((f ∘ Subtype.val) '' u)
  rw [image_comp, isOpen_iff_mem_nhds]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact TorusSurgery.localDiffeomorphismAt_image_mem (hl _ z.property)
    (hs.isOpenMap_subtype_val.image_mem_nhds (hu.mem_nhds hz))

variable {Y : Type} [TopologicalSpace Y] [Space Y] [T2Space X] [T2Space Y]
  {S : TorusSurgery X Z} {mark : X ≃ Y}

theorem preserve (h : S.SurgeryConditions) (d : S.IsSurgeryMarking mark)
    (g : Z ≃ₜ E × (T)) (r : ℝ)
    (hs : ∀ z, z ∈ S.zone ↔ ‖(g z).1‖ < r)
    (ha : ∀ z, z ∈ S.axis ↔ (g z).1 = 0) :
    HasEulerCharacteristic ℚ X v → HasEulerCharacteristic ℚ Y v := by
  have both := cylinder g h.axis_sub hs ha
  rw [exterior_iff (embed h.zone_open h.tube_injective h.tube_localDiffeomorphismAt)
        h.axis_compact h.axis_sub both,
      exterior_iff (embed h.zone_open (h.new_injective mark) d.new_localDiffeomorphismAt)
        h.axis_compact h.axis_sub both,
      ← h.mark_core mark, ← mark.image_compl]
  exact chart_value
    (embed h.core_compact.isClosed.isOpen_compl mark.injective.injOn d.mark_localDiffeomorphismAt).isEmbedding

end Yamabe.Surgery.EulerCharacteristic

end

end OAI
