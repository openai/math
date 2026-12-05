module

public import OAI.Yamabe.Continuation.InfiniteCodimension
public import OAI.Yamabe.Manifolds.Bundle.SobolevSections
public import OAI.Yamabe.Manifolds.SmoothBumps
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.SpinorBlocks
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-! Applying the detection contraction to Sobolev configurations. -/

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology

open Set Topology Filter Manifolds Sobolev
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [HasSmoothBumps ⊤ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {V : VectorBundle X E}

private theorem piece (hV : V.Regular ⊤) (v : E) {x : X} {u : Set X} (h : u ∈ 𝓝 x) :
    ∃ f : X → E, V.SmoothSection ⊤ f ∧ f x = v ∧ ∀ y, y ∉ u → f y = 0 := by
  let c := (V.frame x x).symm v
  let g y := V.frame x y c
  have gx : V.SmoothSectionAt ⊤ g x := Bundle.smoothSectionWithin_of_coord smoothWithin_const (fun y => (V.frame x y).symm_apply_apply c)
  have hn : {y | V.SmoothSectionAt ⊤ g y} ∈ 𝓝 x := gx.eventually (hV x)
  obtain ⟨b,hb,hs,he,-⟩ := HasSmoothBumps.bump (n := ⊤) (inter_mem h hn)
  refine ⟨fun y => b y • g y, fun y => ?_, ?_, ?_⟩
  · by_cases hy : y ∈ tsupport b
    · exact Bundle.SmoothSectionAt.smul (hb y) (hs hy).2
    refine Bundle.smoothSectionAt_zero.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz]
    exact zero_smul _ _
  · beta_reduce
    rw [show b x = 1 from he.self_of_nhds,one_smul]
    exact (V.frame x x).apply_symm_apply v
  · intro y hy
    beta_reduce
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h).1),zero_smul]

private theorem contract_blocks [Domain X] [CompactSpace X] [Infinite X] [T1Space X]
    [FiniteDimensional ℝ E] {F : Type} [AddCommGroup F] [Module ℝ F] {m : ℕ} [HighOrder m]
    (hV : V.Regular ⊤) (p q : E →ₗ[ℝ] F) (both : ∃ v, p v ≠ 0 ∧ q v ≠ 0)
    {U : Set (V.SobolevSections m)} (ho : IsOpen U)
    (mem : ∀ z : V.SobolevSections m, ((∃ x, p (z x) ≠ 0) ∧ ∃ x, q (z x) ≠ 0) → z ∈ U) :
    ContractibleSpace U := by
  let r (i : Bool) := cond i q p
  let detect (i : Bool) : V.SobolevSections m →ₗ[ℝ] (X → F) :=
    { toFun z x := r i (z x)
      map_add' _ _ := funext fun _ => map_add (r i) _ _
      map_smul' _ _ := funext fun _ => map_smul (r i) _ _ }
  refine contract_detect detect ?_ ho (fun z hz => mem z ⟨hz false,hz true⟩)
  intro x s hs hx
  obtain ⟨v,hp,hq⟩ := both
  obtain ⟨f,hf,hfx,hfs⟩ := piece hV v (hs.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨⟨f,hf.sob hV⟩,fun i => ⟨?_,fun y hy => ?_⟩⟩
  · change r i (f x) ≠ 0
    rw [hfx]
    cases i
    · exact hp
    · exact hq
  · change r i (f y) = _
    rw [hfs y (not_not.mpr hy),map_zero]

open Monopole

private theorem both : ∃ v, Spinor.tri v ≠ 0 ∧ Spinor.charged v ≠ 0 := by
  refine ⟨Spinor.mk (fun _ => 1),fun h => ?_,fun h => ?_⟩
  · simpa using congrArg (fun v : Spinor => v (.inl default)) h
  · simpa using congrArg (fun v : Spinor => v (.inr default)) h

public theorem contract_matter [Domain X] [CompactSpace X] [Infinite X] [T1Space X]
    [FiniteDimensional ℝ E] (W : VectorBundle X (E × Spinor)) (hW : W.Regular ⊤)
    (m : ℕ) [HighOrder m] (U : Set (W.SobolevSections m)) (ho : IsOpen U)
    (mem : ∀ z : W.SobolevSections m, ((∃ x, Spinor.tri (z x).2 ≠ 0) ∧ ∃ x, Spinor.charged (z x).2 ≠ 0) →
      z ∈ U) :
    ContractibleSpace U := by
  obtain ⟨v,hv⟩ := both
  exact contract_blocks hW
    (Spinor.tri.toLinearMap.comp (LinearMap.snd ℝ E _))
    (Spinor.charged.toLinearMap.comp (LinearMap.snd ℝ E _))
    ⟨(0,v),hv⟩ ho mem

end Yamabe.Continuation.RationalCohomology

end OAI
