module

public import OAI.NumberTheory.Langlands.WD.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Operations on pairs

Underlying Weil representations are definitionally the corresponding
FRep operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k W W' : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']

namespace WD

variable (D D' : WD k W)

/-- Zero monodromy. -/
@[instance_reducible]
def ofZero (X : FRep k W) (h : X.OpenKer) : WD k W where
  r := X
  N := 0
  nilpotent := IsNilpotent.zero
  relation := by simp
  openKer := h

@[simp] theorem r_ofZero {X : FRep k W} (h : X.OpenKer) : (ofZero X h).r = X := rfl
@[simp] theorem N_ofZero {X : FRep k W} (h : X.OpenKer) : (ofZero X h).N = 0 := rfl

instance : Zero (WD k W) := ⟨ofZero 0 FRep.openKer_zero⟩
instance : One (WD k W) := ⟨ofZero 1 FRep.openKer_one⟩

@[simp] theorem r_zero : (0 : WD k W).r = 0 := rfl
@[simp] theorem N_zero : (0 : WD k W).N = 0 := rfl
@[simp] theorem r_one : (1 : WD k W).r = 1 := rfl
@[simp] theorem N_one : (1 : WD k W).N = 0 := rfl


section

variable {X : FRep k W} {N : Module.End k X}
  (h : ∀ g x, X.ρ g (N x) = (q W : k) ^ deg g • N (X.ρ g x))

include h

omit [CharZero k] in
private theorem power_aux (g : W) (n : ℕ) (x : X) :
    X.ρ g ((N ^ n) x) = ((q W : k) ^ deg g) ^ n • (N ^ n) (X.ρ g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      h, ih, map_smul, mul_smul]

/-- Nilpotence follows automatically from the scaling relation: the nonzero
powers are independent eigenvectors of conjugation by Frobenius. -/
theorem nilpotent_of_relation : IsNilpotent N := by
  by_contra hn
  have hi : Function.Injective (fun n : ℕ => (q W : k) ^ n) := by
    intro i j he
    apply (pow_right_strictMono₀ (one_lt_q (W := W))).injective
    dsimp only at he ⊢
    exact_mod_cast he
  have hli : LinearIndependent k (fun n : ℕ => N ^ n) := by
    apply Module.End.eigenvectors_linearIndependent' (X.ρ.linHom X.ρ (frob W)) _ hi
    intro n
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => hn ⟨n, h0⟩⟩
    rw [Representation.linHom_apply]
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, power_aux h,
      ← Module.End.mul_apply (X.ρ _), ← map_mul, mul_inv_cancel, map_one, deg_frob, zpow_one]
    rfl
  exact @not_finite ℕ _ hli.finite

end

theorem relation_power (g : W) (n : ℕ) (x : D) :
    D.r.ρ g ((D.N ^ n) x) =
      ((q W : k) ^ deg g) ^ n • (D.N ^ n) (D.r.ρ g x) :=
  power_aux D.relation g n x

/-- Build a pair; no nilpotence assumption needed. -/
@[instance_reducible]
def of (X : FRep k W) (h : X.OpenKer) (N : Module.End k X)
    (hN : ∀ g x, X.ρ g (N x) = (q W : k) ^ deg g • N (X.ρ g x)) : WD k W :=
  ⟨X, N, nilpotent_of_relation hN, hN, h⟩

/-- Direct sum. -/
@[instance_reducible]
def prod : WD k W :=
  of (D.r.prod D'.r) (D.openKer.prod D'.openKer) (D.N.prodMap D'.N)
    (fun g x => Prod.ext (D.relation g x.1) (D'.relation g x.2))

@[simp] theorem r_prod : (D.prod D').r = D.r.prod D'.r := rfl

theorem N_prod : (D.prod D').N = D.N.prodMap D'.N := rfl

section

variable {ι : Type} [Finite ι] (A : ι → WD k W)

/-- Finite direct sum. -/
@[instance_reducible]
def pi : WD k W :=
  of (FRep.pi fun i => (A i).r) (FRep.OpenKer.pi fun i => (A i).openKer)
    (LinearMap.pi fun i => (A i).N ∘ₗ LinearMap.proj i)
    (fun g x => funext fun i => (A i).relation g (x i))

@[simp] theorem r_pi : (pi A).r = FRep.pi (fun i => (A i).r) := rfl

theorem N_pi_apply (x : pi A) (i : ι) : (pi A).N x i = (A i).N (x i) := rfl

end

/-- Scale monodromy. -/
@[instance_reducible]
def scale (a : k) : WD k W :=
  of D.r D.openKer (a • D.N) fun g x => by
    simp only [LinearMap.smul_apply, map_smul, D.relation]
    exact smul_comm _ _ _

@[simp] theorem r_scale (a : k) : (D.scale a).r = D.r := rfl

theorem N_scale (a : k) : (D.scale a).N = a • D.N := rfl

/-- Restrict along a compatible homomorphism of Weil groups. -/
@[instance_reducible]
def comp (f : W' →* W) (hf : Compatible f) : WD k W' :=
  of (D.r.comp f) (D.openKer.comp f hf.continuous) D.N fun g x => by
    rw [← hf.q_zpow_deg k]
    exact D.relation (f g) x

@[simp] theorem r_comp (f : W' →* W) (hf : Compatible f) :
    (D.comp f hf).r = D.r.comp f := rfl

theorem N_comp (f : W' →* W) (hf : Compatible f) : (D.comp f hf).N = D.N := rfl


open scoped TensorProduct

theorem tensor_rel (g : W) (z : D ⊗[k] D') :
    TensorProduct.map (D.r.ρ g) (D'.r.ρ g)
      ((D.N.rTensor D' + D'.N.lTensor D) z) =
      (q W : k) ^ deg g • (D.N.rTensor D' + D'.N.lTensor D)
        (TensorProduct.map (D.r.ρ g) (D'.r.ρ g) z) := by
  induction z with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | tmul x y =>
    simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
      TensorProduct.map_tmul, D.relation, D'.relation, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]

/-- Tensor product (monodromy acts by Leibniz rule). -/
@[instance_reducible]
def tensor : WD k W :=
  of (D.r.tensor D'.r) (D.openKer.tensor D'.openKer)
    (D.N.rTensor D' + D'.N.lTensor D) (tensor_rel D D')

@[simp] theorem r_tensor : (D.tensor D').r = D.r.tensor D'.r := rfl

theorem N_tensor : (D.tensor D').N = D.N.rTensor D' + D'.N.lTensor D := rfl

theorem N_tensor_tmul (x : D) (y : D') :
    (D.tensor D').N (x ⊗ₜ[k] y) = (D.N x) ⊗ₜ[k] y + x ⊗ₜ[k] (D'.N y) := by
  rw [N_tensor, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

theorem relation_inv (g : W) (x : D) :
    D.N (D.r.ρ g⁻¹ x) = (q W : k) ^ deg g • D.r.ρ g⁻¹ (D.N x) := by
  rw [D.relation, deg_inv, zpow_neg, smul_inv_smul₀]
  exact zpow_ne_zero _ (cast_q_ne_zero W)

/-- Dual, with negative transpose monodromy. -/
@[instance_reducible]
def dual : WD k W :=
  of D.r.dual D.openKer.dual (-D.N.dualMap) (by
    intro g φ
    change Module.Dual k D at φ
    apply LinearMap.ext
    intro x
    change -φ (D.N (D.r.ρ g⁻¹ x)) = (q W : k) ^ deg g • -φ (D.r.ρ g⁻¹ (D.N x))
    rw [D.relation_inv, map_smul, smul_neg])

@[simp] theorem r_dual : D.dual.r = D.r.dual := rfl

theorem N_dual : D.dual.N = -D.N.dualMap := rfl

/-- Linear maps with monodromy by commutator. Not `WD.Hom`. -/
@[instance_reducible]
def linHom : WD k W :=
  of (D.r.linHom D'.r) (D.openKer.linHom D'.openKer)
    (show Module.End k (D →ₗ[k] D') from
    { toFun := fun φ => D'.N ∘ₗ φ - φ ∘ₗ D.N
      map_add' := by
        intros
        ext
        simp [add_sub_add_comm]
      map_smul' := by
        intros
        ext
        simp [smul_sub] })
    (by
      intro g φ
      change D →ₗ[k] D' at φ
      apply LinearMap.ext
      intro x
      change D'.r.ρ g (D'.N (φ (D.r.ρ g⁻¹ x)) - φ (D.N (D.r.ρ g⁻¹ x))) =
        (q W : k) ^ deg g • (D'.N (D'.r.ρ g (φ (D.r.ρ g⁻¹ x))) -
          D'.r.ρ g (φ (D.r.ρ g⁻¹ (D.N x))))
      rw [map_sub, D'.relation, D.relation_inv, map_smul, map_smul, smul_sub])

@[simp] theorem r_linHom : (D.linHom D').r = D.r.linHom D'.r := rfl

theorem N_linHom_apply (φ : D →ₗ[k] D') :
    (D.linHom D').N φ = D'.N ∘ₗ φ - φ ∘ₗ D.N := rfl

/-- Twist by a character with open kernel. -/
@[instance_reducible]
def twistChar (χ : W →* k) (h : IsOpen (χ.ker : Set W)) : WD k W :=
  of (D.r.twist χ) (D.openKer.twist χ h) D.N fun g x => by
    change χ g • D.r.ρ g (D.N x) =
      (q W : k) ^ deg g • D.N (χ g • D.r.ρ g x)
    rw [D.relation, map_smul]
    exact smul_comm _ _ _

@[simp] theorem r_twistChar (χ : W →* k) (h : IsOpen (χ.ker : Set W)) :
    (D.twistChar χ h).r = D.r.twist χ := rfl

theorem N_twistChar (χ : W →* k) (h : IsOpen (χ.ker : Set W)) : (D.twistChar χ h).N = D.N := rfl

end WD

namespace WeilDegree

variable (W)

/-- Character sending arithmetic Frobenius to `a`. -/
def unramChar (a : kˣ) : W →* k where
  toFun g := (a : k) ^ deg g
  map_one' := by simp
  map_mul' g h := by rw [deg_mul, zpow_add₀ a.ne_zero]

omit [CharZero k] in
@[simp] theorem unramChar_apply (a : kˣ) (g : W) :
    unramChar W a g = (a : k) ^ deg g := rfl

omit [CharZero k] in
theorem isOpen_ker_unramChar (a : kˣ) : IsOpen ((unramChar W a).ker : Set W) :=
  (isOpen_discrete {n : ℤ | (a : k) ^ n = 1}).preimage continuous_deg

/-- Residue cardinality as unit in the coefficient field. -/
def qUnit (k : Type) [Field k] [CharZero k] : kˣ :=
  Units.mk0 _ (cast_q_ne_zero W)

@[simp] theorem coe_qUnit : (qUnit W k : k) = q W := rfl

end WeilDegree

namespace FRep

variable (X : FRep k W)

/-- Unramified twist (not an unramifiedness predicate). -/
@[instance_reducible]
def unram (a : kˣ) : FRep k W := X.twist (unramChar W a)

/-- Tate twist for Weil representations. -/
@[instance_reducible]
def tateWeil (b : ℤ) : FRep k W := X.unram (qUnit W k ^ b)

omit [CharZero k] in
theorem unram_apply (a : kˣ) (g : W) (x : X) :
    (X.unram a).ρ g x = (a : k) ^ deg g • X.ρ g x := rfl

theorem tateWeil_apply (b : ℤ) (g : W) (x : X) :
    (X.tateWeil b).ρ g x = ((q W : k) ^ deg g) ^ b • X.ρ g x := by
  change (((qUnit W k ^ b : kˣ) : k) ^ deg g) • X.ρ g x = _
  rw [Units.val_zpow_eq_zpow_val, coe_qUnit,
    ← zpow_mul, mul_comm b, zpow_mul]

omit [CharZero k] in
theorem OpenKer.unram {X : FRep k W} (h : X.OpenKer) (a : kˣ) :
    (X.unram a).OpenKer := h.twist _ (isOpen_ker_unramChar W a)

theorem OpenKer.tateWeil {X : FRep k W} (h : X.OpenKer) (b : ℤ) :
    (X.tateWeil b).OpenKer := h.unram _

end FRep

namespace WD

variable (D : WD k W)

/-- Twist by unramified character. -/
@[instance_reducible]
def unram (a : kˣ) : WD k W :=
  D.twistChar _ (isOpen_ker_unramChar W a)

/-- Tate twist (`b = 1` multiplies eigenvalues of arithmetic Frobenius by q). -/
@[instance_reducible]
def tate (b : ℤ) : WD k W := D.unram (qUnit W k ^ b)

@[simp] theorem r_unram (a : kˣ) : (D.unram a).r = D.r.unram a := rfl
@[simp] theorem r_tate (b : ℤ) : (D.tate b).r = D.r.tateWeil b := rfl

theorem N_unram (a : kˣ) : (D.unram a).N = D.N := rfl
theorem N_tate (b : ℤ) : (D.tate b).N = D.N := rfl

end WD

end OAI.NumberTheory.Langlands
