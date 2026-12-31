module

public import OAI.NumberTheory.Langlands.SatakeEq.FiniteOrbit
public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-! Realization of an orbit finite representation. -/

public section

namespace OAI.NumberTheory.Langlands.SatakeEq

open Module

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  {ρ : Representation ℂ G E} {x : E}

theorem FiniteOrbit.model (h : FiniteOrbit ρ x Set.univ)
    (hc : Continuous fun g ↦ ρ g x) :
    ∃ X : FRep ℂ G, X.IsContinuous ∧
      ∃ (ι : X →ₗ[ℂ] E) (w : X), Function.Injective ι ∧
        (∀ y, ι y ∈ orbitSpan ρ x Set.univ) ∧
        (∀ g y, ρ g (ι y) = ι (X.ρ g y)) ∧ ι w = x := by
  let W := orbitSpan ρ x Set.univ
  have : FiniteDimensional ℂ W := h.finiteDimensional
  have mem g : ρ g x ∈ W := mem_orbitSpan ρ x (Set.mem_univ g)
  have hx : x ∈ W := by simpa using mem 1
  have inv g : W ≤ W.comap (ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, -, rfl⟩
    simpa [End.mul_apply] using mem (g*k)
  let X := FRep.of (ρ.subrepresentation W inv)
  refine ⟨X, ?_, W.subtype, ⟨x,hx⟩, Subtype.val_injective,
    fun y ↦ y.property, fun _ _ ↦ rfl, rfl⟩
  have orbit y (hy : y ∈ W) : Continuous fun g ↦ ρ g y := by
    induction hy using Submodule.span_induction with
    | zero => simp [continuous_const]
    | add _ _ _ _ h h' => simpa using! h.add h'
    | smul c _ _ h => simpa using! h.const_smul c
    | mem y hy =>
      obtain ⟨k, -, rfl⟩ := hy
      simpa [Function.comp_def] using hc.comp (continuous_mul_const k)
  intro y ℓ
  change Dual ℂ W at ℓ
  exact ℓ.continuous_of_finiteDimensional.comp
    ((orbit _ y.property).subtype_mk (fun g ↦ inv g y.property))

theorem FiniteOrbit.eigen [IsMulCommutative G] (h : FiniteOrbit ρ x Set.univ) (hx : x ≠ 0)
    (hc : Continuous fun g ↦ ρ g x) :
    ∃ y ∈ orbitSpan ρ x Set.univ, y ≠ 0 ∧ ∃ χ : G →ₜ* ℂ, ∀ g, ρ g y = χ g • y := by
  obtain ⟨X,hX,ι,w,hi,hw,hr,rfl⟩ := h.model hc
  have pos : 0 < X.dim := X.dim_pos_iff.mpr ⟨w,0, fun e ↦ hx (by rw [e,map_zero])⟩
  obtain ⟨S, hs⟩ := X.exists_simple_sub pos
  have := hs.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : X.sub S)
  refine ⟨ι v.val, hw _, ?_, ⟨(X.sub S).det,(hX.sub S).continuous_det⟩, fun g ↦ ?_⟩
  · exact fun e ↦ hv (Subtype.ext (hi (e.trans (map_zero ι).symm)))
  · rw [hr, ← map_smul]
    exact congrArg (fun u : X.sub S ↦ ι u.val) (DFunLike.congr_fun
      (FRep.ρ_of_dim_one hs.dim_of_comm g) v)

end OAI.NumberTheory.Langlands.SatakeEq
