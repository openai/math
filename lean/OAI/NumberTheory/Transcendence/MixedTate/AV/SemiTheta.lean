module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineProof

/-!
# Extension with prescribed periods

A positive theta datum lets us generate arbitrary real-linear
maps from complex-linear maps and the Hermitian form.
Thus over ℂ we get an extension with prescribed periods.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.AGp

lemma Theta.Positive.span {k : Type} [Field k] {s : (Sp k).pt ℂ}
    {A : AGp (Sp k)} {L : A.alg.X.Line} {T : A.Theta s L}
    (h : T.Positive) (θ : A.Lie s →ₗ[ℝ] ℂ) :
    ∃ (w : A.Lie s) (l : A.Lie s →ₗ[ℂ] ℂ), ∀ v, θ v = l v - T.H v w := by
  let a (w : A.Lie s) : A.Lie s →ₗ[ℝ] ℂ :=
    { toFun := fun v => T.H v w
      map_add' := by simp
      map_smul' := by simp }
  let F : (A.Lie s × (A.Lie s →ₗ[ℂ] ℂ)) →ₗ[ℝ] (A.Lie s →ₗ[ℝ] ℂ) :=
    { toFun := fun x => x.2.restrictScalars ℝ - a x.1
      map_add' := by intros; ext; simp [a,add_sub_add_comm]
      map_smul' := by intros; ext; simp [a,smul_sub] }
  suffices Function.Surjective F by
    obtain ⟨x,rfl⟩ := this θ
    exact ⟨x.1,x.2,fun _ => rfl⟩
  refine (F.injective_iff_surjective_of_finrank_eq_finrank ?_).mp ?_
  · simp [Module.finrank_linearMap]
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
    ring
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w,l⟩ hw
    have e (v) : l v = T.H v w :=
      sub_eq_zero.mp (DFunLike.congr_fun hw v)
    have : w = 0 := by
      have hi := e (Complex.I • w)
      rw [map_smul] at hi
      rw [smul_eq_mul,e,T.H_smul,Complex.conj_I] at hi
      have : (T.H w w).re = 0 := by
        have hh := congrArg Complex.im hi
        simp at hh
        linarith
      by_contra he
      exact (h w he).ne' this
    subst w
    exact Prod.ext rfl (LinearMap.ext (by simpa using e))

theorem SemiLiftTheory.assemblyStep [ExpTheory] [AppellTheory]
    [Analytic.AlgebraizeMap] : SemiLiftTheory where
  exists_semiLift {B _} h c θ := by
    let q := Sp.pt (.id ℂ)
    obtain ⟨L,T,p⟩ := exists_positive h q
    obtain ⟨w,l,e⟩ := p.span θ
    rw [T.H_eq h] at e
    let a := B.exp q w
    obtain ⟨E⟩ := (lineExt_flat_iff h q).mpr (herm_discrepancy h q L a)
    obtain ⟨C⟩ := discrepancy_chart h E w (B.ratMap_id a).symm θ l e
    refine ⟨⟨E.G,(c.iso E.coord).hom ≫ E.i,E.p,
      E.extension.pre_iso _,C.e,C.proj, ?_, C.period⟩⟩
    intro v
    rw [d_comp,LinearMap.comp_apply,C.tor,c.lie_iso]

end OAI.NumberTheory.Transcendence.AGp
