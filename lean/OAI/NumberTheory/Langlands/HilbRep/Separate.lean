module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.Subrep
import OAI.NumberTheory.Langlands.HilbRep.Schur
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Separating a coefficient identity -/

noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] {π : HilbRep G} {I : Type} [Fintype I]

private theorem aux (hi : π.Irred) (hu : π.Unitary)
    {X : I → π →L[ℂ] π} (hx : LinearIndependent ℂ X)
    {σ : HilbRep G} (hs : σ.Unitary)
    (f : I → σ →L[ℂ] π) (hf : ∀ i, σ.Intertwines π (f i))
    (he : ∀ w, ∑ i, X i (f i w) = 0)
    (j : I) (v : σ) : f j v = 0 := by
  choose c hc using fun i =>
    Intertwines.exists_scalar (T := f i ∘L (f j).adjoint)
      ((hf i).comp ((hf j).adjoint hs hu)) hu hi
  have h i w : f i ((f j).adjoint w) = c i • w := DFunLike.congr_fun (hc i) w
  have hz : ∑ i, c i • X i = 0 := ContinuousLinearMap.ext fun w => by
    simpa [sum_apply, h] using he ((f j).adjoint w)
  apply ext_inner_right ℂ
  intro w
  have h0 : (f j).adjoint w = 0 := by
    rw [← @inner_self_eq_zero ℂ, (f j).adjoint_inner_left, h,
      Fintype.linearIndependent_iff.mp hx c hz, zero_smul, inner_zero_right]
  rw [← (f j).adjoint_inner_right, h0, inner_zero_right, inner_zero_left]

public theorem separate (hi : π.Irred) (hu : π.Unitary)
    {X : I → π →L[ℂ] π} (hx : LinearIndependent ℂ X)
    (v : I → π) (he : ∀ g, ∑ i, X i (π.ρ g (v i)) = 0)
    (j : I) : v j = 0 := by
  let σ : HilbRep G := {
    V := PiLp 2 (fun _ : I => π)
    ρ := {
      toFun := fun g =>
        (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi (fun i => π.ρ g ∘L PiLp.proj _ _ i)
      map_one' := ContinuousLinearMap.ext fun _ => PiLp.ext fun i => π.ρ_one _
      map_mul' := fun _ _ => ContinuousLinearMap.ext fun _ => PiLp.ext fun i => π.ρ_mul .. }
    continuous_ρ := fun x => (PiLp.continuous_toLp _ _).comp
      (continuous_pi (fun i => π.continuous_ρ (x i))) }
  have hs : σ.Unitary := by
    intro g x
    exact (PiLp.norm_eq_of_L2 _).trans ((congrArg Real.sqrt (Finset.sum_congr rfl
      fun _ _ => congrArg (· ^ 2) (hu g _))).trans (PiLp.norm_eq_of_L2 x).symm)
  let p : I → σ →L[ℂ] π := PiLp.proj _ _
  let w : σ := WithLp.toLp 2 v
  let A := Subrep.cyclic (π := σ) w
  let f := fun i => p i ∘L A.emb.toContinuousLinearMap
  have h : ∀ z, ∑ i, X i (f i z) = 0 := by
    let t := ∑ i, X i ∘L p i
    have hh : σ.cyclic w ≤ t.ker := Submodule.span_le.mpr (by
      rintro _ ⟨g,rfl⟩
      change t (σ.ρ g w) = 0
      rw [sum_apply]
      exact he g)
    have hc : A.S ≤ t.ker :=
      SetLike.coe_subset_coe.mp (closure_minimal (SetLike.coe_subset_coe.mpr hh) t.isClosed_ker)
    intro z
    have : t (A.emb z) = 0 := hc (A.emb_mem z)
    rw [sum_apply] at this
    exact this
  exact aux hi hu hx (A.unitary hs) f (fun _ _ _ => rfl) h j
    (⟨w, Subrep.mem_cyclic w⟩ : A.S)

end OAI.NumberTheory.Langlands.HilbRep
