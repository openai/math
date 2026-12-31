module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Continuity
public import OAI.NumberTheory.Langlands.CompactURep

/-!
# Two consequences of unitarizability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard
open Matrix Sites Via

variable {K : Type} [Group K] [TopologicalSpace K] {ι ν : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Voiced

section Mat

variable (m : K →* Matrix ι ι ℂ)

abbrev rep : FRep ℂ K :=
  FRep.of ((toLpLinAlgEquiv 2).toMonoidHom.comp m)

theorem cont (h : Continuous m) : (rep m).IsContinuous := by
  intro x f
  change EuclideanSpace ℂ ι at x
  change EuclideanSpace ℂ ι →ₗ[ℂ] ℂ at f
  exact f.continuous_of_finiteDimensional.comp
    ((PiLp.continuous_toLp 2 _).comp (h.matrix_mulVec continuous_const))
def dual : K →* Matrix ι ι ℂ where
  toFun g := (m g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp

def entries (ρ : FrameRep K ι) : K →* Matrix ι ι ℂ :=
  (Units.coeHom _).comp ρ.toMonoidHom

def tune (Y : URep K) : K →ₜ* unitary (Matrix (Fin Y.dim) (Fin Y.dim) ℂ) :=
  ⟨Y.ρ.codRestrict _ Y.unitary, Y.continuous_ρ.subtype_mk _⟩

def frame (σ : K →ₜ* unitary (Matrix ι ι ℂ)) : FrameRep K ι :=
  ⟨Unitary.toUnits.comp σ.toMonoidHom,
    Units.continuous_iff.mpr ⟨σ.continuous.subtype_val, σ.continuous.subtype_val.star⟩⟩

end Mat

/-- Unitarize framed coefficients. Split pair of intertwiners is enough. -/
theorem calibrateAux (ρ : FrameRep K ι)
    (h : (rep (entries ρ)).UNITARY) :
    ∃ (n : ℕ) (σ : K →ₜ* unitary (Matrix (Fin n) (Fin n) ℂ)),
      ∃ a b, ρ.Intertwines (frame σ) a ∧ (frame σ).Intertwines ρ b ∧ b*a = 1 := by
  obtain ⟨Y,⟨e⟩⟩ := h
  let f : EuclideanSpace ℂ ι ≃ₗ[ℂ] Y.Space := e.toLinearEquiv
  refine ⟨_, tune Y, (toLpLin 2 2).symm f.toLinearMap,
    (toLpLin 2 2).symm f.symm.toLinearMap, fun g => ?_, fun g => ?_, ?_⟩ <;>
    apply (toLpLin 2 2).injective <;>
    simp only [toLpLin_mul _ 2,LinearEquiv.apply_symm_apply,toLpLin_one]
  · exact LinearMap.ext (e.isIntertwining _ _ g)
  · exact LinearMap.ext (e.symm.isIntertwining _ _ g)
  · exact LinearMap.ext f.symm_apply_apply
variable (u : K → H →L[ℂ] H)

/-- Donating a sufficient supply of knots from realization of types. -/
theorem detects [IsTopologicalGroup K]
    (full : ∀ X : FRep ℂ K, X.IsContinuous →
      ∃ (I : Type) (f : I → (X →ₗ[ℂ] H)),
        (∀ i g v, f i (X.ρ g⁻¹ v) = u g (f i v)) ∧
        ∀ v, (∀ i, f i v = 0) → v = 0) :
    Canvas.Detects u := by
  intro ι _ _ ρ m hm
  have h : Continuous (dual (entries ρ)) :=
    ((Units.continuous_val.comp ρ.continuous).comp continuous_inv).matrix_transpose
  obtain ⟨I,f,hf,sep⟩ := full _ (cont _ h)
  change I → EuclideanSpace ℂ ι →ₗ[ℂ] H at f
  let e (j : ι) : EuclideanSpace ℂ ι := PiLp.single 2 j 1
  have ke (v : ι → ℂ) : ∑ j, v j • e j = WithLp.toLp 2 v :=
    PiLp.ext fun k => by simp [e, Pi.single_apply]
  let x i : Col ι H := WithLp.toLp 2 fun j => f i (e j)
  have hx i : mix m (x i) = 0 := hm _ fun g => PiLp.ext fun j => by
    change u g (f i (e j)) = ∑ k, (ρ g).val j k • f i (e k)
    simp_rw [← map_smul]
    rw [← map_sum,ke,← hf]
    congr 1
    change toLpLin 2 2 ((ρ g⁻¹⁻¹).valᵀ) (e j) = _
    rw [inv_inv, toLpLin_apply]
    simp [e]; rfl
  ext j k
  have h : (WithLp.toLp 2 (m j) : EuclideanSpace ℂ ι) = 0 := sep _ fun i => by
    rw [← ke,map_sum]
    simp_rw [map_smul]
    exact congrArg (fun z : Col ι H => z j) (hx i)
  exact congrArg (fun z : EuclideanSpace ℂ ι => z k) h

end Voiced
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
