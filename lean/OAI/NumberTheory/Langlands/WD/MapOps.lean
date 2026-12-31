module

public import OAI.NumberTheory.Langlands.WD.MapBasic
public import OAI.NumberTheory.Langlands.WD.Sums
public import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Operations on WD pairs and scalar extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open RepresentationTheory.Langlands

open scoped TensorProduct

open WeilDegree

variable {k l G H : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group G] [TopologicalSpace G] [WeilDegree G]
  [Group H] [TopologicalSpace H] [WeilDegree H]
  (X Y : WD k G)

section Algebra

variable (l) [Algebra k l]

/-- Distribute scalar extension over binary sum. -/
def baseChangeProdEquiv : ((X.prod Y).baseChange l).Equiv
    ((X.baseChange l).prod (Y.baseChange l)) :=
  ⟨X.r.baseChangeProdEquiv l Y.r,
    DFunLike.congr_fun (LinearBC.prod_natural l X.N Y.N)⟩

/-- Distribute scalar extension over finite sum. -/
def baseChangePiEquiv {ι : Type} [Finite ι] (X : ι → WD k G) :
    ((pi X).baseChange l).Equiv (pi fun i => (X i).baseChange l) :=
  ⟨FRep.baseChangePiEquiv l (fun i => (X i).r),
    DFunLike.congr_fun (LinearBC.pi_natural l (fun i => (X i).N))⟩

/-- Distribute scalar extension over tensor product. -/
def baseChangeTensorEquiv : ((X.tensor Y).baseChange l).Equiv
    ((X.baseChange l).tensor (Y.baseChange l)) :=
  ⟨X.r.baseChangeTensorEquiv l Y.r, by
    have h₁ := LinearBC.tensor_natural l X.N (LinearMap.id (M := Y))
    have h₂ := LinearBC.tensor_natural l (LinearMap.id (M := X)) Y.N
    rw [LinearMap.baseChange_id] at h₁ h₂
    intro x
    rw [N_tensor, N_baseChange, N_tensor,
      LinearMap.baseChange_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x)⟩

/-- Distribute scalar extension over duality. -/
def baseChangeDualEquiv :
    (X.dual.baseChange l).Equiv (X.baseChange l).dual :=
  ⟨X.r.baseChangeDualEquiv l, by
    intro x
    change LinearBC.dualEquiv k l X ((-X.N.dualMap).baseChange l x) = -_
    rw [LinearMap.baseChange_neg, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun (LinearBC.dual_natural l X.N) x)⟩

/-- Distribute scalar extension over internal Hom. -/
def baseChangeLinHomEquiv : ((X.linHom Y).baseChange l).Equiv
    ((X.baseChange l).linHom (Y.baseChange l)) :=
  ⟨X.r.baseChangeLinHomEquiv l Y.r, by
    intro x
    induction x using ((X.linHom Y).isBC_toBaseChange l).inductionOn with
    | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
    | smul _ _ ih => rw [map_smul, map_smul, ih, map_smul, map_smul]
    | mem x =>
      change X →ₗ[k] Y at x
      rw [N_toBaseChange]
      change LinearBC.homEquiv k l X Y
        (1 ⊗ₜ[k] (Y.N ∘ₗ x - x ∘ₗ X.N)) =
        Y.N.baseChange l ∘ₗ LinearBC.homEquiv k l X Y (1 ⊗ₜ[k] x) -
        LinearBC.homEquiv k l X Y (1 ⊗ₜ[k] x) ∘ₗ X.N.baseChange l
      rw [LinearBC.homEquiv_tmul, LinearBC.homEquiv_tmul, one_smul, one_smul,
        LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_comp]⟩

theorem baseChange_comp (f : H →* G) (hf : Compatible f) :
    (X.comp f hf).baseChange l = (X.baseChange l).comp f hf := rfl

theorem baseChange_zero :
    ((0 : WD k G).baseChange l).Iso 0 := by simp [r_baseChange]

theorem baseChange_one :
    ((1 : WD k G).baseChange l).Iso 1 := by
  obtain ⟨e⟩ := FRep.baseChange_one (k := k) (G := G) l
  exact ⟨⟨e, fun x => by
    rw [N_baseChange, N_one, LinearMap.baseChange_zero, LinearMap.zero_apply,
      map_zero, N_one, LinearMap.zero_apply]⟩⟩

theorem baseChange_prod :
    ((X.prod Y).baseChange l).Iso ((X.baseChange l).prod (Y.baseChange l)) :=
  ⟨baseChangeProdEquiv l X Y⟩

theorem baseChange_tensor :
    ((X.tensor Y).baseChange l).Iso ((X.baseChange l).tensor (Y.baseChange l)) :=
  ⟨baseChangeTensorEquiv l X Y⟩

theorem baseChange_dual :
    (X.dual.baseChange l).Iso (X.baseChange l).dual :=
  ⟨baseChangeDualEquiv l X⟩

theorem baseChange_pi {ι : Type} [Finite ι] (X : ι → WD k G) :
    ((pi X).baseChange l).Iso (pi fun i => (X i).baseChange l) :=
  ⟨baseChangePiEquiv l X⟩

theorem baseChange_copies (n : ℕ) :
    ((X.copies n).baseChange l).Iso ((X.baseChange l).copies n) :=
  baseChange_pi l _

theorem baseChange_linHom :
    ((X.linHom Y).baseChange l).Iso ((X.baseChange l).linHom (Y.baseChange l)) :=
  ⟨baseChangeLinHomEquiv l X Y⟩

end Algebra

variable (σ : k →+* l)

theorem map_comp (f : H →* G) (hf : Compatible f) :
    (X.comp f hf).map σ = (X.map σ).comp f hf := rfl

theorem map_zero_iso :
    ((0 : WD k G).map σ).Iso 0 :=
  letI := σ.toAlgebra
  baseChange_zero l

theorem map_one_iso :
    ((1 : WD k G).map σ).Iso 1 :=
  letI := σ.toAlgebra
  baseChange_one l

theorem map_prod_iso :
    ((X.prod Y).map σ).Iso ((X.map σ).prod (Y.map σ)) :=
  letI := σ.toAlgebra
  baseChange_prod l X Y

theorem map_tensor_iso :
    ((X.tensor Y).map σ).Iso ((X.map σ).tensor (Y.map σ)) :=
  letI := σ.toAlgebra
  baseChange_tensor l X Y

theorem map_dual_iso :
    (X.dual.map σ).Iso (X.map σ).dual :=
  letI := σ.toAlgebra
  baseChange_dual l X

theorem map_pi_iso {ι : Type} [Finite ι] (X : ι → WD k G) :
    ((pi X).map σ).Iso (pi fun i => (X i).map σ) :=
  letI := σ.toAlgebra
  baseChange_pi l X

theorem map_copies_iso (n : ℕ) :
    ((X.copies n).map σ).Iso ((X.map σ).copies n) :=
  letI := σ.toAlgebra
  baseChange_copies l X n

theorem map_linHom_iso :
    ((X.linHom Y).map σ).Iso ((X.map σ).linHom (Y.map σ)) :=
  letI := σ.toAlgebra
  baseChange_linHom l X Y

end OAI.NumberTheory.Langlands.WD
