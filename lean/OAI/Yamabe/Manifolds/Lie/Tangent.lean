module
public import OAI.Yamabe.Manifolds.Lie.LogDerivative
public import OAI.Yamabe.Manifolds.BundleTangentRegularity
public import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Smoothness of the left logarithmic derivative

These results differ from the general smoothness of the differential:
the Lie algebra codomain is framed **trivially**, not via the usual
atlas-induced tangent frame.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

open Lie
open scoped LieCharts

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [TopologicalSpace P] [Space P]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {s : Set X} {t : Set P} {x : X} {n : ℕ∞} [RegularModel X (n + 1)]

/-- Take the right-variable differential along a graph. The left derivative
at a point is exactly the ordinary derivative of the centered-coordinate
map into the Banach space. -/
private theorem leftGraph {f : P × X → G} {a : P → X} {p : P}
    (hf : SmoothWithin (n + 1) f (t ×ˢ s) (p, a p)) (ha : SmoothWithin (n + 1) a t p)
    (hp : p ∈ t) (hm : MapsTo a t s) (hs : UniqueDiffOnLeaves s) :
    (((tangentBundle X).pull a).hom 1).SmoothSectionWithin n (fun q ↦ logDerivativeWithin (fun y ↦ f (q, y)) s (a q)) t p := by
  let F := fun z : P × X ↦ log G ((f (z.1, a z.1))⁻¹ * f z)
  have hc : SmoothWithin (n + 1) (fun q ↦ f (q, a q)) t p :=
    hf.comp_of_eq (smoothWithin_id.prodMk ha) (fun _ h ↦ ⟨h, hm h⟩) rfl
  have h₁ : SmoothWithin (n + 1) (fun z : P × X ↦ f (z.1, a z.1)) (t ×ˢ s) (p, a p) :=
    hc.comp_of_eq smoothWithin_fst (fun _ h ↦ h.1) rfl
  have hF : SmoothWithin (n + 1) F (t ×ˢ s) (p, a p) :=
    (h₁.ginv.gmul hf).lie_log (inv_mul_cancel _)
  have hd := hF.smoothSectionWithin_diffWithin_right (m := n) le_rfl ⟨hp, hm hp⟩ hs
  rw [tangentBundle_self] at hd
  have k := Bundle.SmoothSectionWithin.pull (p := fun q ↦ (q, a q)) hd
    (smoothWithin_id.prodMk (ha.of_le (le_self_add ..))) (fun _ h ↦ ⟨h, hm h⟩)
  exact k

theorem SmoothWithin.logDerivativeWithin {f : X → G} (hf : SmoothWithin (n + 1) f s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    ((tangentBundle X).hom 1).SmoothSectionWithin n (logDerivativeWithin f s) s x :=
  leftGraph (a := fun y ↦ y) (f := fun z ↦ f z.2)
    (hf.comp_of_eq smoothWithin_snd (fun _ h ↦ h.2) rfl) smoothWithin_id hx (fun _ h ↦ h) hs

theorem SmoothWithin.logDerivativeWithin_right {f : P × X → G} {z : P × X}
    (hf : SmoothWithin (n + 1) f (t ×ˢ s) z)
    (hz : z ∈ t ×ˢ s) (hs : UniqueDiffOnLeaves s) :
    (((tangentBundle X).pull Prod.snd).hom 1).SmoothSectionWithin n
      (fun w ↦ Lie.logDerivativeWithin (fun y ↦ f (w.1, y)) s w.2) (t ×ˢ s) z :=
  leftGraph (p := z) (s := s) (t := t ×ˢ s) (n := n) (a := Prod.snd) (f := fun z ↦ f (z.1.1, z.2))
    (hf.comp_of_eq (smoothWithin_fst.fst.prodMk smoothWithin_snd) (fun _ h ↦ ⟨h.1.1, h.2⟩) rfl)
    smoothWithin_snd hz (fun _ h ↦ h.2) hs

theorem SmoothAt.logDerivative {f : X → G} (hf : SmoothAt (n + 1) f x) :
    ((tangentBundle X).hom 1).SmoothSectionAt n (logDerivative f) x :=
  letI : RegularModel X 0 := RegularModel.mono (n := n+1) inferInstance bot_le
  SmoothWithin.logDerivativeWithin hf (mem_univ _) uniqueDiffOnLeaves_univ

theorem Smooth.logDerivative {f : X → G} (hf : Smooth (n + 1) f) :
    ((tangentBundle X).hom 1).SmoothSection n (logDerivative f) := fun _ ↦ (hf _).logDerivative

variable (G)

theorem Lie.smooth_logDerivative_exp : Smooth ⊤ (logDerivative (exp G)) := by
  have h := Smooth.logDerivative (n := ⊤) ((smooth_exp G).of_le le_top)
  rw [tangentBundle_self, Bundle.hom_one_one] at h
  exact h

/-- Smoothness of the left Maurer–Cartan form (represented by the identity). -/
theorem Lie.smoothSection_maurerCartanForm :
    ((tangentBundle G).hom 1).SmoothSection ⊤ (fun _ ↦ ContinuousLinearMap.id ℝ (Lie G)) := by
  have h : logDerivative (id : G → G) = fun _ ↦ ContinuousLinearMap.id ℝ (Lie G) :=
    funext fun x ↦ diff_id x
  rw [← h]
  exact smooth_id.logDerivative

end Yamabe.Manifolds

end

end

end OAI
