module

public import OAI.Yamabe.Manifolds.Bundle.StrictProjection
import OAI.Yamabe.Manifolds.Bundle.Clutching
public import OAI.Yamabe.Manifolds.BundlePositiveCharts
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
public import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
import OAI.Yamabe.RoundSphere.PuncturedTopology
import OAI.Yamabe.Manifolds.Bundle.Homotopy
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
# Lifting a bundle via two frames

Given frames on an open cover by two sets, and a transition function lifting
the associated transition on the overlap, we lift the bundle along the
group homomorphism. By refitting, the lift projects strictly to the given bundle.
-/

set_option autoImplicit false

public section

open Set

namespace Yamabe.Manifolds.Bundle

variable {X G H : Type}
  [TopologicalSpace X] [Space X]
  [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]
  {P : Bundle X H} {n : ℕ∞} {s t : Set X}
  {f g : X → H} {u : X → G}

/-- A strict lift by clutching. The group map is surjective with a section
smooth at the identity. Lifted frames are provided with prescribed transition. -/
theorem Regular.clutchLift (hP : P.Regular n)
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = univ)
    (hf : P.SmoothFrameOn n f s) (hg : P.SmoothFrameOn n g t)
    (ρ : G →G H) (σ : H → G) (hσ : ∀ h, ρ (σ h) = h)
    (h1 : σ 1 = 1) (hsa : SmoothAt n σ 1)
    (hu : SmoothOn n u (s ∩ t)) (hu' : ∀ x ∈ s ∩ t, f x = g x * ρ (u x)) :
    ∃ Q : Bundle X G, Q.Regular n ∧ Q.push ρ = P ∧
      ∃ f' g', Q.SmoothFrameOn n f' s ∧ Q.SmoothFrameOn n g' t ∧
        EqOn (ρ ∘ f') f s ∧ EqOn (ρ ∘ g') g t ∧
        ∀ x ∈ s ∩ t, f' x = g' x * u x := by
  classical
  let B := clutch s u
  have hB : B.Regular n := clutch_regular hs ht hc hu
  have hl : B.SmoothFrameOn n (fun _ ↦ 1) s := clutch_left
  have hr : B.SmoothFrameOn n (fun x ↦ (u x)⁻¹) t := clutch_right hs ht hu
  -- The frame equations prescribe the isomorphism downstairs. Pick any setwise lift.
  let v := fun x ↦ σ (if x ∈ s then f x else g x * ρ (u x))
  have hvf (x) (hx : x ∈ s) : ρ (v x) = f x := by simp [v, hσ, hx]
  have hvg (x) (hx : x ∈ t) : ρ (v x) = g x * ρ (u x) := by
    by_cases hx' : x ∈ s
    · rw [hvf x hx', hu' x ⟨hx', hx⟩]
    · simp [v, hσ, hx']
  have hv : (B.push ρ).SmoothBundleMap P n (ρ ∘ v) := by
    have hl' : (B.push ρ).SmoothBundleMapOn P n (ρ ∘ v) s :=
      (hf.mul_inv (hl.push ρ)).congr fun x hx ↦ by simp [hvf x hx]
    have hr' : (B.push ρ).SmoothBundleMapOn P n (ρ ∘ v) t :=
      (hg.mul_inv (hr.push ρ)).congr fun x hx ↦ by simp [hvg x hx]
    intro x
    rcases show x ∈ s ∪ t by rw [hc]; exact mem_univ _ with hx | hx
    · exact hl'.smoothBundleMapAt (hs.mem_nhds hx)
    · exact hr'.smoothBundleMapAt (ht.mem_nhds hx)
  let Q := B.refit ρ σ P v
  have i : B.SmoothBundleMap Q n v := hv.refit hB hP hsa
  refine ⟨Q, hB.refit hP hv h1 hsa, B.push_refit ρ σ P v hσ, _, _, i.smoothBundleMapOn.act hl,
    i.smoothBundleMapOn.act hr, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · simp [hvf x hx]
  · simp [hvg x hx]
  · simp

end Yamabe.Manifolds.Bundle

end
end OAI

namespace OAI

/-!
# Lift along a covering group on a sphere-like manifold

Take a chart and the complement of its center, contractible (by hypothesis).
A bundle has frames on the two pieces. The overlap is a punctured vector space:
simply connected in dimension ≥ 3. So the transition function lifts.
-/

set_option autoImplicit false

public section

open Set Filter Topology
open Yamabe.Fredholm

namespace Yamabe.Manifolds

variable {G H : Type}
  [TopologicalSpace G] [Space G] [Group G] [SmoothGroup G]
  [TopologicalSpace H] [Space H] [Group H] [SmoothGroup H]
  {ρ : G →G H}

omit [SmoothGroup G] [SmoothGroup H] in
private theorem right_inverse (hρ : ρ.IsCover) :
    ∃ σ : H → G, (∀ y, ρ (σ y) = y) ∧ σ 1 = 1 ∧ SmoothAt ⊤ σ 1 := by
  classical
  obtain ⟨f, hf, hff, hrf⟩ := hρ.loc
  let σ := fun y ↦ if ρ (f y) = y then f y else (hρ.surj y).choose
  have he : σ =ᶠ[𝓝 1] f := hrf.mono fun _ hy ↦ ite_eq_left hy
  refine ⟨σ, fun y ↦ ?_, he.self_of_nhds.trans ?_, hf.congr_of_eventuallyEq he⟩
  · unfold σ; split
    · assumption
    · exact (hρ.surj y).choose_spec
  · simpa using hff.self_of_nhds

variable {X E : Type}
  [TopologicalSpace X] [Space X] [Model X E]
  [SecondCountableTopology X] [T3Space X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Unparameterized X] [Boundaryless X] [RegularModel X ⊤]

/-- Positive chart at the prescribed point and a lift (projecting strictly). -/
theorem Bundle.Regular.exists_lift_spherelike (hd : 3 ≤ Module.finrank ℝ E)
    (hρ : ρ.IsCover) {P : Bundle X H} (hP : P.Regular ⊤) (o : Orientation X) (ho : o.Regular)
    (p : LinearOrientation E) (x y₀ : X) (hy : y₀ ≠ x) (h : ℝ × X → X)
    (hs : SmoothOn ⊤ h (Icc 0 1 ×ˢ {x}ᶜ))
    (hm : MapsTo h (Icc 0 1 ×ˢ {x}ᶜ) {x}ᶜ)
    (h01 : ∀ y, y ≠ x → h (0, y) = y₀ ∧ h (1, y) = y) :
    (∃ e : E → X, ∃ e' : X → E, e 0 = x ∧ Function.LeftInverse e' e ∧
      Smooth ⊤ e ∧ SmoothOn ⊤ e' (range e) ∧ IsOpen (range e) ∧ (Orientation.const p).PreservesOrientation o e) ∧
    ∃ Q : Bundle X G, Q.Regular ⊤ ∧ Q.push ρ = P := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ E by omega)
  obtain ⟨e, e', rfl, hsub, he, hpos⟩ :=
    ho.exists_pos_chart p x _ (hP x).eventually_frame
  have hi : Function.LeftInverse e' e := fun y ↦ (he y).eq
  have he_sm : Smooth ⊤ e := fun y ↦ (he y).smoothAt
  have he' : SmoothOn ⊤ e' (range e) := by
    rintro _ ⟨y, rfl⟩
    exact (he y).inv_smoothAt.smoothWithin
  have heo : IsOpenEmbedding e :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨he_sm.continuous, hi.injective, fun _ ho ↦ LocalHomeomorphismAt.isOpen_image ho fun y _ ↦ (he y).localHomeomorphismAt⟩
  refine ⟨⟨e, e', rfl, hi, he_sm, he', heo.isOpen_range, hpos⟩, ?_⟩

  -- Frames on chart and punctured manifold.
  let f := P.frame (e 0)
  have hf : P.SmoothFrameOn ⊤ f (range e) := fun _ hx ↦ Bundle.SmoothFrameAt.smoothFrameWithin (hsub hx)
  obtain ⟨g, hg⟩ := Bundle.frame_contractible (HereditarilyLindelofSpace.isLindelof _)
    hP.regularOn hs hm hy (fun y hy ↦ (h01 y hy).1) (fun y hy ↦ (h01 y hy).2)
  have hc : range e ∪ {e 0}ᶜ = univ :=
    eq_univ_of_forall fun y ↦ (em (y = e 0)).elim (fun h ↦ Or.inl ⟨0, h.symm⟩) Or.inr

  -- Lift the transition.
  obtain ⟨hsc, hl⟩ := RoundSphere.punctured_range hd heo.isEmbedding
  have : SimplyConnectedSpace ↥(range e ∩ {e 0}ᶜ) := hsc
  obtain ⟨u, hu, hu'⟩ := hρ.exists_lift_on
    ((hg.mono inter_subset_right).inv_mul (hf.mono inter_subset_left))

  -- Lift the bundle by clutching.
  obtain ⟨σ, hσ, h1, hsa⟩ := right_inverse hρ
  obtain ⟨Q, hQ, hp, -⟩ := hP.clutchLift heo.isOpen_range isOpen_compl_singleton hc
    hf hg ρ σ hσ h1 hsa hu (fun y _ ↦ by rw [hu']; simp)
  exact ⟨Q, hQ, hp⟩

end Yamabe.Manifolds

end

end OAI
