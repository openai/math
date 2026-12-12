module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lie algebra of a linear algebraic group

We define `lieOf G` as a Lie subalgebra of the matrices — the Zariski tangent space at
the identity in matrix coordinates. This file also defines `lieMap` on homomorphisms
and, more generally, proves compatibility of brackets under differentiation of
representations. We use the adjoint action to compute brackets.
We don't require Zariski-closedness here.

As in Mathlib, use

    attribute [local instance 100] LieRing.ofAssociativeRing

for the Lie algebra of matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix ZTangent

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)}

/-- The tangent vector in matrix coordinates. -/
def tangentMat (g : G) : ZTangent g →ₗ[ℂ] Matrix n n ℂ :=
  derivMap g (fun h => h.val.val)

theorem tangentMat_eq_deriv {g : G} (D : ZTangent g) :
    tangentMat g D = D.deriv (fun h => h.val.val) := rfl

theorem tangentMat_apply {g : G} (D : ZTangent g) (i j : n) :
    tangentMat g D i j = D.eval (fun h => h.val.val i j) :=
  D.deriv_matrix_apply regular_subtype_val.units_val i j

theorem tangentMat_injective (g : G) : Function.Injective (tangentMat g) := by
  intro D E he
  apply zInducing_subtype_val.dmapTo_injective rfl
  apply deriv_gl_injective
  rw [derivMap_apply, dmapTo_deriv _ _ _ regular_units_val.vMatrix,
    derivMap_apply, dmapTo_deriv _ _ _ regular_units_val.vMatrix]
  exact he

instance (g : G) : FiniteDimensional ℂ (ZTangent g) :=
  FiniteDimensional.of_injective (tangentMat g) (tangentMat_injective g)

theorem tangentMat_dmapTo {X : Type} [Preaffine X] {x : X} {f : X → G} (hf : Regular f)
    {g : G} (h : f x = g) (D : ZTangent x) :
    tangentMat g (hf.dmapTo h D) = D.deriv (fun z => (f z).val.val) :=
  D.dmapTo_deriv _ _ regular_subtype_val.units_val.vMatrix

/-! ## Adjoint action -/

section Ad

variable {X : Type} [Group X] [Preaffine X] [RegularMul X]

/-- Differential of conjugation. -/
def tangentAd (g : X) : Module.End ℂ (ZTangent (1 : X)) :=
  ((regular_const.mul regular_id').mul regular_const).dmapTo
    (show g * 1 * g⁻¹ = 1 by simp)

theorem tangentAd_one : tangentAd (1 : X) = LinearMap.id := by
  unfold tangentAd
  apply Regular.dmapTo_of_id
  simp

theorem tangentAd_mul (g h : X) : tangentAd (g * h) = tangentAd g * tangentAd h := by
  change _ = (tangentAd g).comp (tangentAd h)
  simp only [tangentAd, Regular.dmapTo_comp]
  apply Regular.dmapTo_congr
  simp [mul_assoc]

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {ρ : X →* A}

/-- Equivariance of infinitesimal representations. -/
theorem deriv_tangentAd (hr : VRegular ρ) (g : X) (D : ZTangent (1 : X)) :
    (tangentAd g D).deriv ρ = ρ g * D.deriv ρ * ρ (g⁻¹) := by
  rw [tangentAd, D.dmapTo_deriv _ _ hr]
  simp only [map_mul]
  rw [D.deriv_mul_const (vRegular_const.mul hr), D.deriv_const_mul hr]

variable [RegularInv X]

omit [RegularMul X]

theorem deriv_rep_inv (hr : VRegular ρ) (D : ZTangent (1 : X)) :
    D.deriv (fun x => ρ (x⁻¹)) = - D.deriv ρ := by
  have h := D.deriv_mul hr (hr.comp regular_inv)
  simp only [← map_mul, mul_inv_cancel, map_one, deriv_const, inv_one, mul_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem deriv_conj (hr : VRegular ρ) (D : ZTangent (1 : X)) (a : A) :
    D.deriv (fun g => ρ g * a * ρ (g⁻¹)) = ⁅D.deriv ρ, a⁆ := by
  rw [D.deriv_mul (hr.mul vRegular_const) (hr.comp regular_inv), D.deriv_mul_const hr,
    deriv_rep_inv hr, inv_one, map_one, one_mul, mul_one, mul_neg]
  rw [LieRing.of_associative_ring_bracket, sub_eq_add_neg]

end Ad

/-- The canonical inclusion as a matrix-valued monoid homomorphism. -/
def matIncl (G : Subgroup (GL n ℂ)) : G →* Matrix n n ℂ :=
  (Units.coeHom _).comp G.subtype

theorem vRegular_matIncl (G : Subgroup (GL n ℂ)) : VRegular (matIncl G) :=
  regular_subtype_val.units_val.vMatrix

theorem tangentMat_ad (g : G) (D : ZTangent (1 : G)) :
    tangentMat _ (tangentAd g D) = g.val.val * tangentMat _ D * (g.val⁻¹).val :=
  deriv_tangentAd (vRegular_matIncl G) g D

theorem vRegular_tangentAd_apply (D : ZTangent (1 : G)) :
    VRegular fun g : G => tangentAd g D := by
  apply VRegular.of_map _ (tangentMat_injective _)
  exact (((vRegular_matIncl G).mul vRegular_const).mul ((vRegular_matIncl G).comp regular_inv)).congr
    fun g => (tangentMat_ad g D).symm

/-- Tangent bracket computed via Ad. -/
def tangentBracket (D E : ZTangent (1 : G)) : ZTangent (1 : G) :=
  D.deriv (fun g => tangentAd g E)

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

theorem deriv_tangentBracket {ρ : G →* A} (hr : VRegular ρ)
    (D E : ZTangent (1 : G)) :
    (tangentBracket D E).deriv ρ = ⁅D.deriv ρ, E.deriv ρ⁆ := by
  rw [← deriv_conj hr]
  exact (D.deriv_map (vRegular_tangentAd_apply E) (derivMap _ ρ)).symm.trans
    (D.deriv_congr fun g => deriv_tangentAd hr g E)

theorem tangentMat_bracket (D E : ZTangent (1 : G)) :
    tangentMat _ (tangentBracket D E) = ⁅tangentMat _ D, tangentMat _ E⁆ :=
  deriv_tangentBracket (vRegular_matIncl G) D E

/-! ## Lie algebra -/

/-- The Lie algebra, as a Lie subalgebra of the matrices. -/
def lieOf (G : Subgroup (GL n ℂ)) : LieSubalgebra ℂ (Matrix n n ℂ) where
  __ := (tangentMat (1 : G)).range
  lie_mem' := by
    rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
    exact ⟨_, tangentMat_bracket D E⟩

theorem mem_lieOf {a : Matrix n n ℂ} :
    a ∈ lieOf G ↔ ∃ D : ZTangent (1 : G), tangentMat _ D = a := Iff.rfl

theorem tangentMat_mem_lieOf (D : ZTangent (1 : G)) :
    tangentMat _ D ∈ lieOf G := ⟨D, rfl⟩

/-- Canonical identification of the tangent space at 1 with the Lie algebra. -/
def tangentLie (G : Subgroup (GL n ℂ)) : ZTangent (1 : G) ≃ₗ[ℂ] lieOf G :=
  LinearEquiv.ofInjective _ (tangentMat_injective _)

@[simp]
theorem coe_tangentLie (D : ZTangent (1 : G)) :
    (tangentLie G D : Matrix n n ℂ) = tangentMat _ D := rfl

@[simp]
theorem tangentMat_tangentLie_symm (x : lieOf G) :
    tangentMat _ ((tangentLie G).symm x) = (x : Matrix n n ℂ) :=
  congrArg Subtype.val ((tangentLie G).apply_symm_apply _)

theorem tangentLie_bracket (D E : ZTangent (1 : G)) :
    tangentLie G (tangentBracket D E) = ⁅tangentLie G D, tangentLie G E⁆ :=
  Subtype.ext (tangentMat_bracket D E)

theorem conj_mem_lieOf {g : GL n ℂ} (hg : g ∈ G) {x : Matrix n n ℂ} (hx : x ∈ lieOf G) :
    g.val * x * (g⁻¹).val ∈ lieOf G := by
  obtain ⟨D, rfl⟩ := hx
  exact ⟨_, tangentMat_ad (⟨g, hg⟩ : G) D⟩

theorem deriv_mem_lieOf {X : Type} [Preaffine X] {x : X} {f : X → GL n ℂ}
    (hf : Regular f) (hm : ∀ z, f z ∈ G) (h : f x = 1) (D : ZTangent x) :
    D.deriv (fun z => (f z).val) ∈ lieOf G := by
  let F : X → G := fun z => ⟨f z, hm z⟩
  have hF : Regular F := hf.subtype_mk hm
  have he : F x = 1 := Subtype.ext h
  exact ⟨_, tangentMat_dmapTo hF he D⟩

theorem lieOf_mono {H : Subgroup (GL n ℂ)} (h : G ≤ H) : lieOf G ≤ lieOf H := by
  rintro _ ⟨D, rfl⟩
  exact deriv_mem_lieOf regular_subtype_val (fun g => h g.prop) rfl D

/-! ## Infinitesimal representations -/

/-- Differentiate a representation (here an algebra-valued homomorphism). -/
def lieDeriv (ρ : G →* A) (hr : VRegular ρ) : lieOf G →ₗ⁅ℂ⁆ A where
  __ := (derivMap (1 : G) ρ).comp (tangentLie G).symm.toLinearMap
  map_lie' := by
    intro x y
    change ((tangentLie G).symm _).deriv _ =
      ⁅((tangentLie G).symm x).deriv _, ((tangentLie G).symm y).deriv _⁆
    obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
    obtain ⟨E, rfl⟩ := (tangentLie G).surjective y
    rw [← tangentLie_bracket]
    simp only [LinearEquiv.symm_apply_apply]
    exact deriv_tangentBracket hr D E

theorem lieDeriv_eq (ρ : G →* A) (hr : VRegular ρ) (x : lieOf G) :
    lieDeriv ρ hr x = ((tangentLie G).symm x).deriv ρ := rfl

@[simp]
theorem lieDeriv_tangentLie (ρ : G →* A) (hr : VRegular ρ) (D : ZTangent (1 : G)) :
    lieDeriv ρ hr (tangentLie G D) = D.deriv ρ := by
  rw [lieDeriv_eq, LinearEquiv.symm_apply_apply]

theorem lieDeriv_matIncl (x : lieOf G) :
    lieDeriv (matIncl G) (vRegular_matIncl G) x = x :=
  tangentMat_tangentLie_symm x

variable {H : Subgroup (GL m ℂ)}

/-- Restrict codomain to a Lie subalgebra. -/
def lieCodRestrict {L L' : Type*} [LieRing L] [LieRing L'] [LieAlgebra ℂ L] [LieAlgebra ℂ L']
    (f : L →ₗ⁅ℂ⁆ L') (S : LieSubalgebra ℂ L') (h : ∀ x, f x ∈ S) :
    L →ₗ⁅ℂ⁆ S where
  toFun x := ⟨f x, h x⟩
  map_add' x y := Subtype.ext (map_add f x y)
  map_smul' c x := Subtype.ext (map_smul f c x)
  map_lie' := Subtype.ext (LieHom.map_lie f _ _)

/-- The Lie homomorphism induced by a regular group homomorphism. -/
def lieMap (f : G →* H) (hf : Regular f) : lieOf G →ₗ⁅ℂ⁆ lieOf H :=
  lieCodRestrict (lieDeriv ((matIncl H).comp f) ((vRegular_matIncl H).comp hf))
    (lieOf H) fun x => by
      rw [lieDeriv_eq]
      exact deriv_mem_lieOf hf.subtype_val (fun g => (f g).prop)
        (congrArg Subtype.val (map_one f)) _

theorem coe_lieMap (f : G →* H) (hf : Regular f) (x : lieOf G) :
    (lieMap f hf x : Matrix m m ℂ) =
      ((tangentLie G).symm x).deriv (fun g => (f g).val.val) := rfl

theorem lieMap_eq (f : G →* H) (hf : Regular f) (x : lieOf G) :
    lieMap f hf x = tangentLie H (hf.dmapTo (map_one f) ((tangentLie G).symm x)) := by
  apply Subtype.ext
  rw [coe_lieMap, coe_tangentLie, tangentMat_dmapTo]

theorem lieMap_tangentLie (f : G →* H) (hf : Regular f) (D : ZTangent (1 : G)) :
    lieMap f hf (tangentLie G D) = tangentLie H (hf.dmapTo (map_one f) D) := by
  rw [lieMap_eq, LinearEquiv.symm_apply_apply]

theorem lieDeriv_comp (ρ : H →* A) (hr : VRegular ρ) (f : G →* H) (hf : Regular f)
    (x : lieOf G) :
    lieDeriv (ρ.comp f) (hr.comp hf) x = lieDeriv ρ hr (lieMap f hf x) := by
  rw [lieMap_eq, lieDeriv_tangentLie, dmapTo_deriv _ _ _ hr]
  rfl

theorem lieMap_comp {k : Type} [Fintype k] [DecidableEq k] {J : Subgroup (GL k ℂ)}
    (g : H →* J) (hg : Regular g) (f : G →* H) (hf : Regular f) (x : lieOf G) :
    lieMap (g.comp f) (hg.comp hf) x = lieMap g hg (lieMap f hf x) := by
  rw [lieMap_eq, lieMap_eq f, lieMap_tangentLie, Regular.dmapTo_dmapTo]

@[simp]
theorem lieMap_id (x : lieOf G) : lieMap (MonoidHom.id G) regular_id x = x :=
  Subtype.ext (tangentMat_tangentLie_symm x)

@[simp]
theorem coe_lieMap_inclusion {K : Subgroup (GL n ℂ)} (h : G ≤ K) (x : lieOf G) :
    (lieMap (Subgroup.inclusion h) (regular_subgroup_inclusion h) x : Matrix n n ℂ) =
      (x : Matrix n n ℂ) :=
  tangentMat_tangentLie_symm x

def lieConj (g : G) : lieOf G →ₗ⁅ℂ⁆ lieOf G :=
  lieMap (MulAut.conj g).toMonoidHom (regular_const.mulAut_conj regular_id)

theorem lieConj_tangentLie (g : G) (D : ZTangent (1 : G)) :
    lieConj g (tangentLie G D) = tangentLie G (tangentAd g D) :=
  lieMap_tangentLie _ _ _

@[simp]
theorem coe_lieConj (g : G) (x : lieOf G) :
    (lieConj g x : Matrix n n ℂ) = g.val.val * (x : Matrix n n ℂ) * (g.val⁻¹).val := by
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  rw [lieConj_tangentLie, coe_tangentLie, tangentMat_ad, coe_tangentLie]

theorem lieDeriv_conj (ρ : G →* A) (hr : VRegular ρ) (g : G) (x : lieOf G) :
    lieDeriv ρ hr (lieConj g x) = ρ g * lieDeriv ρ hr x * ρ (g⁻¹) := by
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  rw [lieConj_tangentLie, lieDeriv_tangentLie, lieDeriv_tangentLie, deriv_tangentAd hr]

theorem lieMap_conj (f : G →* H) (hf : Regular f) (g : G) (x : lieOf G) :
    lieMap f hf (lieConj g x) = lieConj (f g) (lieMap f hf x) := by
  apply Subtype.ext
  rw [coe_lieConj, ← Subgroup.coe_inv, ← map_inv]
  exact lieDeriv_conj ((matIncl H).comp f) ((vRegular_matIncl H).comp hf) g x

/-- The adjoint representation. -/
def adjointRep (G : Subgroup (GL n ℂ)) : G →* Module.End ℂ (lieOf G) where
  toFun g := (lieConj g).toLinearMap
  map_one' := by
    ext x : 1
    change lieConj 1 x = x
    apply Subtype.ext
    simp
  map_mul' g h := by
    ext x : 1
    change lieConj (g*h) x = lieConj g (lieConj h x)
    apply Subtype.ext
    simp [mul_assoc]

theorem adjointRep_apply (g : G) (x : lieOf G) :
    adjointRep G g x = lieConj g x := rfl

theorem vRegular_adjointRep (G : Subgroup (GL n ℂ)) :
    VRegular (adjointRep G) := by
  apply vRegular_linearMap.mpr
  intro x
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  simp only [adjointRep_apply, lieConj_tangentLie]
  exact (vRegular_tangentAd_apply D).map (tangentLie G).toLinearMap

theorem lieDeriv_adjointRep (x y : lieOf G) :
    lieDeriv (adjointRep G) (vRegular_adjointRep G) x y = ⁅x, y⁆ := by
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  obtain ⟨E, rfl⟩ := (tangentLie G).surjective y
  rw [lieDeriv_tangentLie, ← tangentLie_bracket]
  calc
    _ = D.deriv (fun g => adjointRep G g (tangentLie G E)) :=
      (D.deriv_map (vRegular_adjointRep G) (LinearMap.applyₗ (tangentLie G E))).symm
    _ = _ := by
      simp only [adjointRep_apply, lieConj_tangentLie]
      exact D.deriv_map (vRegular_tangentAd_apply E) (tangentLie G).toLinearMap

/-! ## Right trivializations -/

variable {X W Y : Type} [Preaffine X] [Preaffine W] [Preaffine Y] [Group Y] [RegularMul Y]

/-- Translate tangent vectors to the identity, by right multiplication. -/
def rightTriv (y : Y) : ZTangent y ≃ₗ[ℂ] ZTangent (1 : Y) where
  __ := (regular_id'.mul regular_const).dmapTo (mul_inv_cancel y)
  invFun := (regular_id'.mul regular_const).dmapTo (one_mul y)
  left_inv := Regular.dmapTo_leftInverse _ _ _ _ (fun z => inv_mul_cancel_right z y)
  right_inv := Regular.dmapTo_leftInverse _ _ _ _ (fun z => mul_inv_cancel_right z y)

theorem rightTriv_apply (y : Y) (D : ZTangent y) :
    rightTriv y D = (regular_id'.mul regular_const).dmapTo (mul_inv_cancel y) D := rfl

theorem rightTriv_one : rightTriv (1 : Y) = LinearEquiv.refl .. := by
  apply LinearEquiv.ext
  intro D
  have h := (regular_id'.mul (regular_const (y := (1 : Y)⁻¹))).dmapTo_of_id
    (x := 1) (by simp)
  exact DFunLike.congr_fun h D

theorem rightTriv_symm_apply (y : Y) (D : ZTangent (1 : Y)) :
    (rightTriv y).symm D = (regular_id'.mul regular_const).dmapTo (one_mul y) D := rfl

namespace Regular
variable {f g : X → Y} {x : X}

/-- Right logarithmic derivative. -/
def dlog (hf : Regular f) (x : X) : ZTangent x →ₗ[ℂ] ZTangent (1 : Y) :=
  (rightTriv (f x)).toLinearMap.comp (hf.dmap x)

theorem dlog_eq (hf : Regular f) {y : Y} (h : f x = y) (D : ZTangent x) :
    hf.dlog x D = rightTriv y (hf.dmapTo h D) := by subst y; rfl

theorem dlog_eq' (hf : Regular f) (x : X) :
    hf.dlog x = (hf.mul regular_const).dmapTo (mul_inv_cancel (f x)) :=
  dmapTo_comp hf (regular_id'.mul regular_const) rfl (mul_inv_cancel (f x))

theorem dlog_congr (hf : Regular f) (hg : Regular g) (h : ∀ z, f z = g z) :
    hf.dlog x = hg.dlog x := by obtain rfl := funext h; rfl

theorem dlog_const (y : Y) (x : X) :
    (regular_const (y := y)).dlog x = 0 := by
  rw [dlog_eq']
  apply dmapTo_of_const

theorem dlog_comp {p : W → X} (hf : Regular f) (hp : Regular p)
    {w : W} (h : p w = x) (D : ZTangent w) :
    (hf.comp' hp).dlog w D = hf.dlog x (hp.dmapTo h D) := by subst x; rfl

theorem dlog_mul (hf : Regular f) (hg : Regular g) (D : ZTangent x) :
    (hf.mul hg).dlog x D =
      hf.dlog x D + tangentAd (f x) (hg.dlog x D) := by
  have hr : Regular (fun p : Y × Y => p.1 * p.2 * (f x * g x)⁻¹) :=
    regular_mul.mul regular_const
  have h := (hf.prodMk hg).dmapTo_dmapTo hr (x := x) rfl (mul_inv_cancel (f x * g x)) D
  rw [dlog_eq']
  refine h.symm.trans ?_
  rw [dmapTo_pair hf hg rfl rfl, dmapTo_prod, dlog_eq', dlog_eq', tangentAd]
  simp only [dmapTo_dmapTo]
  refine congrArg₂ _ (DFunLike.congr_fun (dmapTo_congr _ _ _ _ ?_) _)
    (DFunLike.congr_fun (dmapTo_congr _ _ _ _ ?_) _)
  · simp [mul_assoc]
  · simp [mul_assoc]

theorem dlog_inv [RegularInv Y] (hf : Regular f) (D : ZTangent x) :
    hf.inv.dlog x D = - tangentAd ((f x)⁻¹) (hf.dlog x D) := by
  have he := hf.inv.dlog_mul hf D
  rw [(hf.inv.mul hf).dlog_congr regular_const (fun _ => inv_mul_cancel _),
    dlog_const, LinearMap.zero_apply] at he
  exact eq_neg_of_add_eq_zero_left he.symm

variable {Z : Type} [Preaffine Z] [Group Z] [RegularMul Z]

theorem dlog_monoidHom_comp {p : Y →* Z} (hp : Regular p) (hf : Regular f) (D : ZTangent x) :
    (hp.comp' hf).dlog x D = hp.dmapTo (map_one p) (hf.dlog x D) := by
  rw [dlog_eq', dlog_eq', dmapTo_dmapTo]
  refine DFunLike.congr_fun (dmapTo_congr _ _ _ _ ?_) _
  simp

theorem rightTriv_dmapTo {p : Y →* Z} (hp : Regular p)
    {y : Y} {z : Z} (h : p y = z) (D : ZTangent y) :
    rightTriv z (hp.dmapTo h D) = hp.dmapTo (map_one p) (rightTriv y D) := by
  subst z
  exact hp.dlog_monoidHom_comp regular_id D

end Regular

/-- Right logarithmic coordinate identification of tangent vectors with Lie elements. -/
def rightLie (g : G) : ZTangent g ≃ₗ[ℂ] lieOf G :=
  (rightTriv g).trans (tangentLie G)

theorem rightLie_eq (g : G) (D : ZTangent g) :
    rightLie g D = tangentLie G (rightTriv g D) := rfl

theorem coe_rightLie (g : G) (D : ZTangent g) :
    (rightLie g D : Matrix n n ℂ) = tangentMat g D * (g.val⁻¹).val := by
  rw [rightLie_eq, coe_tangentLie, rightTriv_apply, tangentMat_dmapTo]
  exact D.deriv_mul_const (vRegular_matIncl G) _

theorem tangentMat_rightLie_symm (g : G) (x : lieOf G) :
    tangentMat g ((rightLie g).symm x) = (x : Matrix n n ℂ) * g.val.val := by
  obtain ⟨D, rfl⟩ := (rightLie g).surjective x
  rw [LinearEquiv.symm_apply_apply, coe_rightLie, mul_assoc, Units.inv_mul, mul_one]

theorem rightLie_dmapTo (f : G →* H) (hf : Regular f) {g : G} {h : H} (he : f g = h)
    (D : ZTangent g) :
    rightLie h (hf.dmapTo he D) = lieMap f hf (rightLie g D) := by
  rw [rightLie_eq, hf.rightTriv_dmapTo, rightLie_eq, lieMap_tangentLie]

end OAI.NumberTheory.Transcendence.Groups
