module

public import OAI.NumberTheory.Transcendence.Deep.Et.AdicOps
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Tensor

/-!
# Recording adic étale classes over extended coefficients

For rings of coefficients \(M → D\), with D a \(Z/p^n\)-algebra,
record an M-linear combination of integral étale classes as an étale
class with coefficients D. This is applied for each n with a complete
ring of coefficients and its reductions.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cell

open Deep

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {I J : Type*} [Category* I] [Category* J]
variable (W : Cell J) (F : J ⥤ Scheme.{0}) (i : ℤ)
variable {M D : Type*} [CommRing M] [CommRing D]
  [Algebra ℤ_[p] M] [Algebra ℤ_[p] D]
variable (σ : ZMod (p^n) →+* D) (q : M →+* D)

/-! ## Automatic p-adic linearity -/

def adicLift {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℤ_[p] A] [Module ℤ_[p] B] [Module ℤ_[p] C]
    [IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) C] (f : A →+ B →+ C) :
    A ⊗[ℤ_[p]] B →ₗ[ℤ_[p]] C :=
  TensorProduct.lift
    { toFun := fun a => adicLinear p (f a)
      map_add' := by intro a b; ext; simp
      map_smul' := by
        intro t a
        ext b
        exact adic_smul (f.flip b) t a }

section
include σ
omit [Fact p.Prime] [Algebra ℤ_[p] D] in
lemma pow_smul_hex (x : W.HEX F D i) : p^n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul D, ← map_natCast σ, ZMod.natCast_self, map_zero, zero_smul]

lemma hausdorff_hex : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) (W.HEX F D i) where
  haus' x h := by
    obtain ⟨y, rfl⟩ := (mem_adic _ _).mp (SModEq.zero.mp (h n))
    exact W.pow_smul_hex F i σ y

end

/-! ## Definition -/

/-- Recording at a finite level. -/
def recordLevel :
    M ⊗[ℤ_[p]] W.HEX F (ZMod (p^n)) i →ₗ[ℤ_[p]] W.HEX F D i :=
  letI := W.hausdorff_hex F i σ
  adicLift
    { toFun := fun a => q a • W.postEX F i σ.toAddMonoidHom
      map_zero' := by simp
      map_add' := fun a b => by rw [map_add, add_smul] }

lemma recordLevel_tmul (a : M) (x : W.HEX F (ZMod (p^n)) i) :
    W.recordLevel F i σ q (a ⊗ₜ[ℤ_[p]] x) = q a • W.coeffEX F i σ x := rfl

abbrev projEX (p : ℕ) [Fact p.Prime] (n : ℕ) :
    W.ETZX F p i →ₗ[ℤ_[p]] W.HEX F (ZMod (p^n)) i :=
  (W.etTowerX F p i).proj n

/-- Record a tensor of integral étale classes. -/
def record :
    M ⊗[ℤ_[p]] W.ETZX F p i →ₗ[ℤ_[p]] W.HEX F D i :=
  (W.recordLevel F i σ q).comp ((W.projEX F i p n).lTensor M)

lemma record_tmul (a : M) (x : W.ETZX F p i) :
    W.record F i σ q (a ⊗ₜ[ℤ_[p]] x) = q a • W.coeffEX F i σ (x n) := rfl

lemma record_smul (a : M) (x : M ⊗[ℤ_[p]] W.ETZX F p i) :
    W.record F i σ q (a • x) = q a • W.record F i σ q x := by
  induction x with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b x =>
    rw [TensorProduct.smul_tmul', record_tmul, record_tmul, smul_eq_mul a b, map_mul,
      mul_smul]

/-! ## Changing coefficients and level -/

section

variable {N D' : Type*} [CommRing N] [CommRing D']
variable {m : ℕ} (τ : ZMod (p^m) →+* D')

omit [Algebra ℤ_[p] D] in
lemma coeffEX_zmod (h : m ≤ n) (β : D →+* D')
    (x : W.HEX F (ZMod (p^n)) i) :
    W.coeffEX F i β (W.coeffEX F i σ x) =
      W.coeffEX F i τ ((W.etTowerX F p i).map h x) := by
  rw [etTowerX_map, coeffEX_apply, coeffEX_apply, coeffEX_apply,
    ← postEX_comp_apply, ← postEX_comp_apply]
  have e : β.comp σ = τ.comp (ZMod.castHom (pow_dvd_pow p h) _) := Subsingleton.elim _ _
  have e' : β.toAddMonoidHom.comp σ.toAddMonoidHom =
      τ.toAddMonoidHom.comp ((ATower.base p).map h) := congrArg RingHom.toAddMonoidHom e
  rw [e']

variable [Algebra ℤ_[p] N] [Algebra ℤ_[p] D']
variable (r : N →+* D') (h : m ≤ n) (β : D →+* D')

lemma postEX_recordLevel_tmul (a : M) (b : N) (e : β (q a) = r b)
    (x : W.HEX F (ZMod (p^n)) i) :
    W.postEX F i β.toAddMonoidHom (W.recordLevel F i σ q (a ⊗ₜ[ℤ_[p]] x)) =
      W.recordLevel F i τ r (b ⊗ₜ[ℤ_[p]] ((W.etTowerX F p i).map h x)) := by
  rw [recordLevel_tmul, recordLevel_tmul, ← coeffEX_apply, map_smulₛₗ, e,
    W.coeffEX_zmod F i σ τ h β]

include h in
lemma postEX_record (α : M →ₐ[ℤ_[p]] N) (e : ∀ a, β (q a) = r (α a))
    (x : M ⊗[ℤ_[p]] W.ETZX F p i) :
    W.postEX F i β.toAddMonoidHom (W.record F i σ q x) =
      W.record F i τ r (tensorCoeff α x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [tensorCoeff_tmul, record_tmul, record_tmul,
      ← coeffEX_apply, map_smulₛₗ, e, W.coeffEX_zmod F i σ τ h β, x.compat]

end

/-! ## Naturality -/

variable {W} in
lemma pullEX_record {W' : Cell J} (f : W' ⟶ W) (x : M ⊗[ℤ_[p]] W.ETZX F p i) :
    pullEX F D i f (W.record F i σ q x) =
      W'.record F i σ q ((pullETZX F p i f).baseChange M x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, record_tmul, record_tmul, map_smul,
      coeffEX_apply, ← postEX_pullEX]
    rfl

variable {F} in
lemma natEX_record {G : J ⥤ Scheme.{0}} (f : G ⟶ F) (x : M ⊗[ℤ_[p]] W.ETZX F p i) :
    W.natEX D i f (W.record F i σ q x) =
      W.record G i σ q ((W.natETZX p i f).baseChange M x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, record_tmul, record_tmul, map_smul,
      coeffEX_apply, ← postEX_natEX]
    rfl

lemma mapEX_record (X : Cell I) (K : I ⥤ J)
    (x : M ⊗[ℤ_[p]] (X.map K).ETZX F p i) :
    X.mapEX K F D i ((X.map K).record F i σ q x) =
      X.record (K ⋙ F) i σ q ((X.mapETZX K F p i).toLinearMap.baseChange M x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, record_tmul, record_tmul, map_smul,
      coeffEX_apply, mapEX_postEX]
    rfl

variable {i} in
lemma shiftEX_record {s j : ℤ} (h : s + j = i)
    (x : M ⊗[ℤ_[p]] (W.shift s).ETZX F p i) :
    W.shiftEX F D h ((W.shift s).record F i σ q x) =
      W.record F j σ q ((W.shiftETZX F p h).toLinearMap.baseChange M x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, record_tmul, record_tmul, map_smul,
      coeffEX_apply, shiftEX_postEX]
    rfl

end OAI.NumberTheory.Transcendence.Cell
