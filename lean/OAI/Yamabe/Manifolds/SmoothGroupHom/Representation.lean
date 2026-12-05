module

public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-!
# Smooth linear representations

We encode a representation of a smooth group on a real normed vector space
by a smooth homomorphism to GL. This file contains some basic constructors.
Completeness or finite dimension are not needed.

* `SmoothGroupHom.trivialGL G E`
* `SmoothGroupHom.conjGL ρ e`: move along a continuous linear equivalence
* `SmoothGroupHom.prodGL ρ σ`: direct sum (prod norm)
* `SmoothGroupHom.arrowGL ρ σ`: continuous linear maps
* `SmoothGroupHom.piGL ρ`: finite product

See `OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative` for formulas expressing their differentials.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open scoped Yamabe.NormedInstances

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]

namespace SmoothGroupHom
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ρ : G →G E ≃L[ℝ] E) (σ : G →G F ≃L[ℝ] F)

/-- Trivial representation. -/
def trivialGL (G : Type*) [Group G] [TopologicalSpace G] [Space G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : G →G E ≃L[ℝ] E where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul _).symm
  smooth' := smooth_const

@[simp] theorem trivialGL_apply (g : G) : trivialGL G E g = 1 := rfl

/-- Transport a representation along a continuous linear equivalence. -/
def conjGL (e : E ≃L[ℝ] F) : G →G F ≃L[ℝ] F where
  toFun g := e.symm.trans ((ρ g).trans e)
  map_one' := by
    rw [map_one]
    exact ContinuousLinearEquiv.ext (funext e.apply_symm_apply)
  map_mul' g h := by
    rw [map_mul]
    apply ContinuousLinearEquiv.ext
    funext x
    change e (ρ g (ρ h (e.symm x))) = e (ρ g (e.symm (e (ρ h (e.symm x)))))
    rw [e.symm_apply_apply]
  smooth' := smooth_const.cle_trans (ρ.smooth.cle_trans smooth_const)

theorem conjGL_apply (e : E ≃L[ℝ] F) (g : G) :
    ρ.conjGL e g = e.symm.trans ((ρ g).trans e) := rfl

@[simp] theorem conjGL_apply_apply (e : E ≃L[ℝ] F) (g : G) (x : F) :
    ρ.conjGL e g x = e (ρ g (e.symm x)) := rfl

/-- Product representation. -/
def prodGL : G →G (E × F) ≃L[ℝ] (E × F) where
  toFun g := (ρ g).prodCongr (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul]; rfl
  smooth' := ρ.smooth.prodCongr σ.smooth

theorem prodGL_apply (g : G) : ρ.prodGL σ g = (ρ g).prodCongr (σ g) := rfl

@[simp] theorem prodGL_apply_apply (g : G) (x : E × F) :
    ρ.prodGL σ g x = (ρ g x.1, σ g x.2) := rfl

/-- Representation on continuous linear maps. -/
def arrowGL : G →G (E →L[ℝ] F) ≃L[ℝ] (E →L[ℝ] F) where
  toFun g := (ρ g).arrowCongr (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul]; rfl
  smooth' := ρ.smooth.arrowCongr σ.smooth

theorem arrowGL_apply (g : G) : ρ.arrowGL σ g = (ρ g).arrowCongr (σ g) := rfl

@[simp] theorem arrowGL_apply_apply (g : G) (T : E →L[ℝ] F) (x : E) :
    ρ.arrowGL σ g T x = σ g (T ((ρ g).symm x)) := rfl

end SmoothGroupHom

section Pi
variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

private def piMapL : ((i : ι) → E i →L[ℝ] F i) →L[ℝ] ((i : ι) → E i) →L[ℝ] (i : ι) → F i :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.piMap
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1 fun f => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i => ?_
      exact ((f i).le_opNorm (x i)).trans
        (mul_le_mul (norm_le_pi_norm f i) (norm_le_pi_norm x i) (norm_nonneg _) (norm_nonneg _))

variable {X : Type*} [TopologicalSpace X] [Space X]
  {f : ∀ i, X → E i ≃L[ℝ] F i}
  {n : ℕ∞} {x : X} {s : Set X}

@[jet] theorem SmoothWithin.piCongrRight (hf : ∀ i, SmoothWithin n (f i) s x) :
    SmoothWithin n (fun x => ContinuousLinearEquiv.piCongrRight fun i => f i x) s x := by
  refine smoothWithin_cle_iff_pair.mpr ⟨?_, ?_⟩
  · have h : SmoothWithin n (fun x i => (f i x : E i →L[ℝ] F i)) s x :=
      smoothWithin_pi.mpr fun i => (hf i).cle_coe
    exact h.clm (piMapL (E := E) (F := F))
  · have h : SmoothWithin n (fun x i => ((f i x).symm : F i →L[ℝ] E i)) s x :=
      smoothWithin_pi.mpr fun i => (hf i).cle_symm.cle_coe
    exact h.clm (piMapL (E := F) (F := E))

theorem SmoothAt.piCongrRight (hf : ∀ i, SmoothAt n (f i) x) :
    SmoothAt n (fun x => ContinuousLinearEquiv.piCongrRight fun i => f i x) x :=
  SmoothWithin.piCongrRight hf

theorem SmoothOn.piCongrRight (hf : ∀ i, SmoothOn n (f i) s) :
    SmoothOn n (fun x => ContinuousLinearEquiv.piCongrRight fun i => f i x) s :=
  fun x hx => SmoothWithin.piCongrRight fun i => hf i x hx

theorem Smooth.piCongrRight (hf : ∀ i, Smooth n (f i)) :
    Smooth n (fun x => ContinuousLinearEquiv.piCongrRight fun i => f i x) :=
  fun x => SmoothAt.piCongrRight fun i => hf i x

namespace SmoothGroupHom

variable (τ : ∀ i, G →G E i ≃L[ℝ] E i)

/-- Product representation. -/
def piGL : G →G (∀ i, E i) ≃L[ℝ] (∀ i, E i) where
  toFun g := ContinuousLinearEquiv.piCongrRight fun i => τ i g
  map_one' := by simp only [map_one]; rfl
  map_mul' g h := by simp only [map_mul]; rfl
  smooth' := Smooth.piCongrRight fun i => (τ i).smooth

theorem piGL_apply (g : G) : piGL τ g =
    ContinuousLinearEquiv.piCongrRight fun i => τ i g := rfl

@[simp] theorem piGL_apply_apply (g : G) (x : ∀ i, E i) (i : ι) :
    piGL τ g x i = τ i g (x i) := rfl

end SmoothGroupHom
end Pi

end Yamabe.Manifolds

end

end

end OAI
