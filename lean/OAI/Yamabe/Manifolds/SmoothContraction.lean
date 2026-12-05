module
public import OAI.Yamabe.Manifolds.SmoothApproximation
public import Mathlib.Topology.Homotopy.Contractible

namespace OAI

/-!
# Smooth contraction on a contractible open set
-/

public section

open Set

namespace Yamabe.Manifolds

theorem smooth_contraction {X E : Type*}
    [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ∞) [HasSmoothBumps n X] [SecondCountableTopology X] [RegularModel X n] [Unparameterized X] [Boundaryless X]
    {s : Set X} (hs : IsOpen s) [ContractibleSpace s] :
    ∃ x₀ ∈ s, ∃ f : ℝ × X → X,
      SmoothOn n f (Icc 0 1 ×ˢ s) ∧ MapsTo f (Icc 0 1 ×ˢ s) s ∧
      ∀ x ∈ s, f (0, x) = x₀ ∧ f (1, x) = x := by
  classical
  obtain ⟨x₀, h⟩ := id_nullhomotopic s
  obtain ⟨H⟩ := h.symm
  have h₀ : (fun x => (H (0, x)).val) = fun _ => x₀.val :=
    funext fun x => congrArg Subtype.val (H.apply_zero x)
  have h₁ : (fun x => (H (1, x)).val) = Subtype.val :=
    funext fun x => congrArg Subtype.val (H.apply_one x)
  obtain ⟨F, hF, hm, e₀, e₁⟩ := approx_smooth_homotopy (n := n)
    (show Continuous (fun p => (H p).val) from continuous_subtype_val.comp H.continuous)
    (by rw [h₀]; exact smooth_const)
    (by rw [h₁]; exact smooth_subtype_val)
    hs (fun p => (H p).property)
  let i (x : X) : s := if hx : x ∈ s then ⟨x, hx⟩ else x₀
  have e (x : X) (hx : x ∈ s) : (i x).val = x := by simp [i, hx]
  have hi : SmoothOn n i s := smoothOn_subtype_iff.mpr (smoothOn_id.congr e)
  refine ⟨x₀, x₀.property, (fun p => F (p.1, i p.2)), ?_, fun p _ => hm _, ?_⟩
  · exact hF.comp_smoothOn (smoothOn_fst.prodMk (hi.comp smoothOn_snd fun _ hp => hp.2))
  · intro x hx
    exact ⟨(e₀ _).trans (congrFun h₀ _), (e₁ _).trans ((congrFun h₁ _).trans (e x hx))⟩

end Yamabe.Manifolds

end

end OAI
