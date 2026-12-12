module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# The contragredient affine representation

We use the contragredient of `AGL.sym`: a module of polynomials.
There is a linear-invariant reading (constant term) which after translations
probes all coordinates.

After substituting many copies of the original space, this representation can
test arbitrary polynomial relations in a linear automorphism's entries. See
`rho`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups PolyAction

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)

/-- Representation of affine transformations on polynomial coefficients. -/
def rep : AGL ι R →* GL (Mon ι d) R :=
  glDual.comp (AGL.sym d)

/-- Restrict to linear transformations. -/
def lin : GL ι R →* GL (Mon ι d) R :=
  (rep d).comp AGL.linear

/-- Restrict further to a product of copies of the same transformation. -/
def rho : GL ι R →* GL (Mon (ι × ι) d) R :=
  (lin d).comp (glCopies ι)

lemma lin_eq (g : GL ι R) : lin d g = rep d (AGL.linear g) := rfl

lemma rho_eq (g : GL ι R) : rho d g = lin d (glCopies ι g) := rfl

lemma val_rep (g : AGL ι R) :
    (rep d g).val = (AGL.sym d g⁻¹).valᵀ := by
  rw [map_inv]; rfl

lemma val_lin (g : GL ι R) :
    (lin d g).val = (affMat d g⁻¹.val 0)ᵀ := by
  rw [lin_eq, val_rep, ← map_inv]
  rfl

lemma val_rho (g : GL ι R) :
    (rho d g).val = (affMat d (glCopies ι g⁻¹).val 0)ᵀ := by
  rw [rho_eq, val_lin, map_inv]

lemma map_rep (σ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map σ (rep d g) = rep d (AGL.map σ g) := by
  simp only [rep, MonoidHom.comp_apply, map_glDual, AGL.map_sym]

lemma map_lin (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (lin d g) = lin d (GeneralLinearGroup.map σ g) := by
  rw [lin_eq, lin_eq, map_rep, AGL.map_linear]

lemma map_rho (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (rho d g) = rho d (GeneralLinearGroup.map σ g) := by
  rw [rho_eq, rho_eq, map_lin, map_glCopies]

omit [Fintype ι] in
lemma evalVec_zero :
    evalVec d (0 : ι → R) = Pi.single 0 1 := by
  funext m
  by_cases h : m = 0
  · simp [h]
  have hm : m.val.degree ≠ 0 := fun e => h (Mon.ext ((Finsupp.degree_eq_zero_iff _).mp e))
  rw [Pi.single_apply, ite_eq_right h]
  simpa only [zero_smul, zero_pow hm, zero_mul] using evalVec_smul (0 : R) 0 m

lemma rep_read (g : AGL ι R) :
    (rep d g).val 0 = evalVec d g⁻¹.offset := by
  rw [val_rep]
  have h := AGL.sym_mulVec_evalVec d g⁻¹ 0
  rw [evalVec_zero, mulVec_single_one, AGL.act_zero] at h
  exact h

lemma rep_shift_read (x : ι → R) :
    (rep d (AGL.shift (-x))).val 0 = evalVec d x := by
  rw [rep_read, AGL.shift_neg, inv_inv, AGL.offset_shift]

lemma lin_reader (g : GL ι R) (v : Mon ι d → R) :
    ((lin d g).val *ᵥ v) 0 = v 0 := by
  change (rep d (AGL.linear g)).val 0 ⬝ᵥ v = _
  rw [rep_read, ← map_inv, AGL.offset_linear, evalVec_zero, single_dotProduct, one_mul]

open MvPolynomial (bind₁)

/-- Action is pullback by the inverse. -/
lemma rep_mulVec_coeffVec (g : AGL ι R) {p : MvPolynomial ι R}
    (hp : p.totalDegree ≤ d) :
    (rep d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine g⁻¹.lin.val g⁻¹.offset) p) := by
  rw [val_rep, AGL.val_sym, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]

lemma rho_mulVec_coeffVec (g : GL ι R) {p : MvPolynomial (ι × ι) R}
    (hp : p.totalDegree ≤ d) :
    (rho d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine (glCopies ι g⁻¹).val 0) p) := by
  rw [val_rho, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]

end OAI.NumberTheory.Transcendence.LoopD
