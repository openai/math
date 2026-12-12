module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Representation Matrix MatrixGroups

section Permutation
variable (k : Type*) [Semiring k] (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- Permutation representation (all, not just finitely supported, coefficients). -/
def perm : Representation k G (X → k) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => funext fun x => by
    change f ((1 : G)⁻¹ • x) = f x
    simp
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [_root_.mul_inv_rev, mul_smul h⁻¹]

lemma perm_apply (g : G) (f : X → k) (x : X) :
    perm k G X g f x = f (g⁻¹ • x) := rfl

/-- In the finite case this agrees with Mathlib's `Representation.ofMulAction`. -/
def permEquiv [Finite X] : (ofMulAction k G X).Equiv (perm k G X) where
  toLinearEquiv := (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k X)
  isIntertwining' g := LinearMap.ext fun f => funext fun x => coeff_ofMulAction g f x

end Permutation

local instance factInterp (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

section Adjoint
variable (p : Nat.Primes)

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod p)
abbrev matZero := LinearMap.ker (traceLinearMap (Fin 2) (ZMod p) (ZMod p))
abbrev MatZero := ↥(matZero p)

def AdGL : Representation (ZMod p) (GL (Fin 2) (ZMod p)) (Mat p) where
  toFun g := LinearMap.mulLeftRight (ZMod p) (g.val, g⁻¹.val)
  map_one' := LinearMap.ext fun A => by simp
  map_mul' g h := LinearMap.ext fun A => by simp [mul_assoc]

lemma AdGL_apply (g) (A) : AdGL p g A = g.val * A * g⁻¹.val := rfl

/-- Adjoint representation on the full matrix algebra. -/
def Ad : Representation (ZMod p) PGL(2, ZMod p) (Mat p) :=
  ProjGenLinGroup.lift (AdGL p) (by
    refine MonoidHom.ext fun c => LinearMap.ext fun A => ?_
    let g := GeneralLinearGroup.scalar (Fin 2) c
    have hc : Commute g.val A := Matrix.scalar_commute c.val (Commute.all _) A
    change AdGL p g A = A
    rw [AdGL_apply, hc.eq]
    exact Units.mul_inv_cancel_right A g)

lemma Ad_mk (g) (A) : Ad p (ProjGenLinGroup.mk g) A = g.val * A * g⁻¹.val := rfl

lemma trace_Ad (g) (A) : (Ad p g A).trace = A.trace :=
  ProjGenLinGroup.induction_on g fun g => trace_units_conj g A

/-- Adjoint representation on trace-zero matrices. -/
def AdZero : Representation (ZMod p) PGL(2, ZMod p) (MatZero p) :=
  (Ad p).subrepresentation _ (by
    intro g A hA
    exact (trace_Ad p g A).trans hA)

lemma val_AdZero (g) (A) : (AdZero p g A).val = Ad p g A.val := rfl

variable {p} {G : Type*} [Group G] (ρ : G →* GL (Fin 2) (ZMod p))
def proj := ProjGenLinGroup.mk.comp ρ
abbrev projG := (proj ρ).range

scoped instance pgl_finite : Finite PGL(2, ZMod p) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

end Adjoint

variable (p : Nat.Primes) (G : Type) [Group G]
local notation "Rep" => Representation (ZMod p) G

abbrev ValuationOnReps :=
  ∀ {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M], Rep M → ℤ

structure IsValuationOnReps (d : ValuationOnReps p G) : Prop where
  iso {M N : Type} [AddCommGroup M] [AddCommGroup N]
      [Module (ZMod p) M] [Module (ZMod p) N] [Finite M] [Finite N]
      {μ : Rep M} {ν : Rep N} (e : μ.Equiv ν) : d μ = d ν
  prod {M N : Type} [AddCommGroup M] [AddCommGroup N]
      [Module (ZMod p) M] [Module (ZMod p) N] [Finite M] [Finite N]
      (μ : Rep M) (ν : Rep N) : d (μ.prod ν) = d μ + d ν

/-- Subadditivity or additivity on short exact sequences. -/
def SESLaw (d : ValuationOnReps p G) (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {L M N : Type}
      [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
      [Module (ZMod p) L] [Module (ZMod p) M] [Module (ZMod p) N]
      [Finite L] [Finite M] [Finite N]
      {ℓ : Rep L} {μ : Rep M} {ν : Rep N}
      (i : ℓ.IntertwiningMap μ) (π : μ.IntertwiningMap ν),
      Function.Injective i → Function.Exact i π → Function.Surjective π →
      R (d μ) (d ℓ + d ν)

/-- For a subadditive function vanishing on permutation representations,
one actually has additivity on short exact sequences. -/
def SESUpgrade : Prop :=
  ∀ (p : Nat.Primes) (G : Type) [Group G] [Finite G] (d : ValuationOnReps p G),
    IsValuationOnReps p G d → SESLaw p G d (· ≤ ·) →
    (∀ H : Subgroup G, d (perm (ZMod p) G (G ⧸ H)) = 0) →
    SESLaw p G d (· = ·)

variable {G} in
def Admissible (H : Subgroup G) : Prop := p.val = 5 ∨ ¬ p.val ∣ Nat.card H

def VanishesOnPerm [Finite G] (d : ValuationOnReps p G) : Prop :=
  ∀ H : Subgroup G, Admissible p H → d (perm (ZMod p) G (G ⧸ H)) = 0

def Interpolate : Prop :=
  ∀ (p : Nat.Primes), p.val ≤ 5 →
    ∀ (G : Type) [Group G] [Finite G] (d : ValuationOnReps p G),
      IsValuationOnReps p G d → (p.val = 5 → SESLaw p G d (· ≤ ·)) →
      VanishesOnPerm p G d →
      ∀ (f : G →* PGL(2, ZMod p)), Function.Injective f →
        (p.val = 2 → d ((Ad p).comp f) = 0) ∧
        (p.val ≠ 2 → d ((AdZero p).comp f) = 0)

end OAI.NumberTheory.Transcendence.Modularity.Def
