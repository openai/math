module

public import OAI.NumberTheory.Langlands.RS.Packet
public import OAI.NumberTheory.Langlands.RS.Fiber.WhFiber
public import OAI.NumberTheory.Langlands.RS.Factored
import OAI.NumberTheory.Langlands.RS.Factor

/-!
# Eulerianity of adelic Whittaker functions

This module factors the functions themselves (not the integrals). It uses only
equivariance and multilinearity of the global functional, not its origin as a Fourier
coefficient. There is no need to choose an isomorphism class parametrizing local
Whittaker models: a family includes the local spaces on the nose.
-/

@[expose] public section

noncomputable section

open Function Filter

namespace OAI.NumberTheory.Langlands.RS

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

/-- A vacuum tuple is invariant almost everywhere under the standard maximal
compact. There are no nonvanishing conditions. -/
def Family.IsVacuum (A : Family n F) (vac : A.Vec) : Prop :=
  ∀ᶠ v : Place F in cofinite, ∀ g ∈ MGL.maxK n v.Comp, (A v).act g (vac v) = vac v

variable {A : Family n F}

theorem Family.IsVacuum.eventually_act {vac : A.Vec} (hvac : A.IsVacuum vac)
    (g : MGL n (Adele F)) {x : A.Vec} (hx : ∀ᶠ v in cofinite, x v = vac v) :
    ∀ᶠ v in cofinite, A.act g x v = vac v := by
  filter_upwards [hvac, hx, MGL.eventually_maxK g] with v hv he hg
  rw [act, he]
  exact hv _ hg

namespace Realization

variable (W : Realization A) (ψ : ∀ v : Place F, AddCharacter v.Comp)

/-- Equivariance at identity for single local unipotent elements. -/
def IsWh : Prop :=
  ∀ x v (u : MGL.unip n v.Comp),
    W x (MGL.single v u.val) = (ψ v).whit u * W x 1

/-- Factored Whittaker model over the vacuum. -/
structure WhFactors (vac : A.Vec) where
  c : ℂ
  c_ne : c ≠ 0
  L : ∀ v, (A v).V →L[ℂ] ℂ
  isWh (v) : (A v).IsWh (ψ v) (L v)
  ne (v) : L v ≠ 0
  normalized : ∀ᶠ v in cofinite, L v (vac v) = 1
  factored (x : A.Vec) (hx : ∀ᶠ v in cofinite, x v = vac v) :
    Factored (W x) (fun v => (A v).coeff (L v) (x v)) c

section

variable [DecidableEq (Place F)]

/-- The continuous global functional with all but one entry fixed. -/
def slice (x : A.Vec) (v) : (A v).V →L[ℂ] ℂ where
  toFun t := W (update x v t) 1
  map_add' _ _ := W.add ..
  map_smul' _ _ := W.smul ..
  cont := (W.continuous_update x v).comp (continuous_id.prodMk continuous_const)

lemma slice_apply (x) (v) (t) :
    W.slice x v t = W (update x v t) 1 := rfl

lemma slice_act (x) (v) (g) (t) :
    W.slice x v ((A v).act g t) = W (update x v t) (MGL.single v g) := by
  have he : A.act (MGL.single v g) (update x v t) = update x v ((A v).act g t) := by
    funext w
    by_cases h : w = v
    · subst w
      simp only [Family.act, MGL.eval_single, update_self]
    · rw [Family.act, MGL.eval_single_of_ne h, map_one, update_of_ne h, update_of_ne h]
      rfl
  rw [slice_apply, ← he, ← W.equivariant, one_mul]

lemma continuous_coeff_slice (x) (v) (t) :
    Continuous ((A v).coeff (W.slice x v) t) := by
  unfold Fiber.coeff
  simp only [slice_act]
  exact (W.continuous _).comp (MGL.continuous_single _)

variable {W ψ}

lemma IsWh.isWh_slice (h : W.IsWh ψ) (x) (v) :
    (A v).IsWh (ψ v) (W.slice x v) := by
  intro u t
  rw [slice_act, h, slice_apply]

end

variable {W ψ}

/-- A nonzero global functional factors, by local uniqueness. -/
theorem nonempty_whFactors (h : W.IsWh ψ)
    (hu : ∀ v, (A v).WhUnique (ψ v))
    {vac : A.Vec} (hvac : A.IsVacuum vac)
    {y : A.Vec} (hy : ∀ᶠ v in cofinite, y v = vac v) (hn : W y 1 ≠ 0) :
    Nonempty (W.WhFactors ψ vac) := by
  classical
  let L (v) := (W y 1)⁻¹ • W.slice y v
  have hL (v) : (A v).IsWh (ψ v) (L v) := (h.isWh_slice y v).smul _
  have norm (v) : L v (y v) = 1 := by
    rw [show L v = _ • W.slice y v from rfl, smul_apply, slice_apply, update_eq_self]
    exact inv_mul_cancel₀ hn
  refine ⟨⟨_, hn, L, hL, ?_, ?_, ?_⟩⟩
  · intro v e
    have := norm v
    rw [e, zero_apply] at this
    exact zero_ne_one this
  · filter_upwards [hy] with v hv
    rw [← hv, norm]
  intro x hx
  constructor

  · intro v
    exact (continuous_const (y := (W y 1)⁻¹)).smul (W.continuous_coeff_slice y v (x v))
  · filter_upwards [hy, hx, hvac] with v hyv hxv hv
    intro g hg
    rw [Fiber.coeff, hxv, hv _ hg, ← hyv, norm]
  · intro g
    have hxy : ∀ᶠ v in cofinite, A.act g x v = y v := by
      filter_upwards [hvac.eventually_act g hx, hy] with v hxv hyv
      exact hxv.trans hyv.symm
    rw [show W x g = W (A.act g x) 1 by simpa using W.equivariant x 1 g]
    refine eq_mul_finprod (f := fun z => W z 1) (L := fun v => (L v : _ → ℂ)) ?_ norm hxy
    intro z v t
    exact (hu v).eq_mul (hL v) (norm v) (h.isWh_slice z v) t

theorem Restricted.nonempty_whFactors {vac : A.Vec} (hres : W.Restricted vac)
    (h : W.IsWh ψ) (hu : ∀ v, (A v).WhUnique (ψ v))
    (hvac : A.IsVacuum vac) (hn : ∃ x g, W x g ≠ 0) :
    Nonempty (W.WhFactors ψ vac) := by
  obtain ⟨x, g, hx⟩ := hn
  have hy : W (A.act g x) 1 ≠ 0 := by rwa [← W.equivariant, one_mul]
  exact Realization.nonempty_whFactors h hu hvac (hres _ _ hy) hy

end Realization
end OAI.NumberTheory.Langlands.RS
