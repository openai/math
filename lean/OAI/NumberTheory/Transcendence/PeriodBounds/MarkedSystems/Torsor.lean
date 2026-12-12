module

public import OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Finite torsors

Syntax for a finite étale algebra with a group action making each complex
fiber a torsor. Only the fiber condition at points over ℂ. Intended for
finite-type bases in characteristic zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

structure Torsor (R : Type) [CommRing R] (G : Type) [Group G] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  [etale : Algebra.Etale R A]
  [finite : Module.Finite R A]
  act : G →* (A ≃ₐ[R] A)
  nonempty (x : R →+* ℂ) : Nonempty (Sol x A)
  unique (x : R →+* ℂ) (y z : Sol x A) : ∃! g : G, y.comp (act g⁻¹) = z

attribute [instance] Torsor.ring Torsor.alg Torsor.etale Torsor.finite

variable {R : Type} [CommRing R] {G H : Type} [Group G] [Group H]

instance : CoeSort (Torsor R G) Type := ⟨Torsor.A⟩

namespace Torsor

variable (T : Torsor R G)
variable {K : Type*} [CommRing K] {x : R →+* K}

def push (g : G) (y : T →+* K) : T →+* K :=
  y.comp (T.act g⁻¹)

def pushSol (g : G) (y : Sol x T) : Sol x T :=
  y.comp (T.act g⁻¹)

@[simp] theorem push_apply (g : G) (y : T →+* K) (t : T) :
    T.push g y t = y (T.act g⁻¹ t) := rfl

@[simp] theorem pushSol_toRingHom (g : G) (y : Sol x T) :
    (T.pushSol g y).toRingHom = T.push g y.toRingHom := rfl

@[simp] theorem pushSol_apply (g : G) (y : Sol x T) (t : T) :
    T.pushSol g y t = y (T.act g⁻¹ t) := rfl

@[simp] theorem push_one (y : T →+* K) : T.push 1 y = y := by ext; simp

theorem push_mul (g h : G) (y : T →+* K) :
    T.push (g * h) y = T.push g (T.push h y) := by ext; simp

@[simp] theorem pushSol_one (y : Sol x T) : T.pushSol 1 y = y := by ext; simp

theorem pushSol_mul (g h : G) (y : Sol x T) :
    T.pushSol (g * h) y = T.pushSol g (T.pushSol h y) := by ext; simp

theorem bijective_pushSol {x : R →+* ℂ} (y : Sol x T) :
    Function.Bijective (fun g ↦ T.pushSol g y) :=
  (Function.bijective_iff_existsUnique _).mpr (T.unique x y)

end Torsor

@[ext] structure TorsorMap (u : G →* H) (T : Torsor R G) (S : Torsor R H) where
  ψ : S →ₐ[R] T
  comm (g : G) (s : S) : T.act g (ψ s) = ψ (S.act (u g) s)

namespace TorsorMap

variable {u : G →* H} {T : Torsor R G} {S : Torsor R H}
variable {K : Type*} [CommRing K] {x : R →+* K}

@[simp] theorem push_comp (f : TorsorMap u T S) (g : G) (y : T →+* K) :
    (T.push g y).comp f.ψ = S.push (u g) (y.comp f.ψ) := by
  ext s
  simpa using congrArg y (f.comm g⁻¹ s)

@[simp] theorem pushSol_comp (f : TorsorMap u T S) (g : G) (y : Sol x T) :
    (T.pushSol g y).comp f.ψ = S.pushSol (u g) (y.comp f.ψ) := by
  ext s
  simpa using congrArg y (f.comm g⁻¹ s)

end TorsorMap

/-! ## Base change -/

open scoped TensorProduct

variable (B : Type) [CommRing B] [Algebra R B]

namespace Torsor

variable (T : Torsor R G)

noncomputable def baseAct : G →* (B ⊗[R] T ≃ₐ[B] B ⊗[R] T) where
  toFun g := Algebra.TensorProduct.congr (.refl) (T.act g)
  map_one' := by ext x; induction x <;> simp_all
  map_mul' := by intro g h; ext x; induction x <;> simp_all

theorem baseAct_tmul (g : G) (b : B) (t : T) :
    T.baseAct B g (b ⊗ₜ t) = b ⊗ₜ T.act g t := by
  simp [baseAct]

theorem tensorEquiv_baseAct {K : Type*} [CommRing K] {x : B →+* K} (g : G)
    (y : Sol x (B ⊗[R] T)) :
    Sol.tensorEquiv (y.comp (T.baseAct B g).toAlgHom) =
      (Sol.tensorEquiv y).comp (T.act g).toAlgHom := by
  ext t
  change y (T.baseAct B g (1 ⊗ₜ t)) = y (1 ⊗ₜ T.act g t)
  rw [baseAct_tmul]

noncomputable def baseChange : Torsor B G where
  A := B ⊗[R] T
  act := T.baseAct B
  nonempty x := (T.nonempty _).map Sol.tensorEquiv.symm
  unique x y z := by
    simp_rw [← Sol.tensorEquiv.injective.eq_iff (a := y.comp _), tensorEquiv_baseAct]
    exact T.unique _ _ _

end Torsor

namespace TorsorMap

variable {u : G →* H} {T : Torsor R G} {S : Torsor R H}

noncomputable def baseChange (f : TorsorMap u T S) :
    TorsorMap u (T.baseChange B) (S.baseChange B) where
  ψ := Algebra.TensorProduct.map (AlgHom.id B B) f.ψ
  comm g := by
    change ∀ z : B ⊗[R] S, T.baseAct B g (Algebra.TensorProduct.map _ f.ψ z) =
      Algebra.TensorProduct.map _ f.ψ (S.baseAct B (u g) z)
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul => simp [Torsor.baseAct_tmul, comm]
    | add _ _ hx hy => simp [hx, hy]

end TorsorMap

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor

/-- Optional (scoped); beware diamonds if R = ℚ or if unfolding a Torsor
whose implementation has its own ℚ-instance. -/
scoped instance (priority := low) {R G : Type} [CommRing R] [Algebra ℚ R] [Group G]
    (T : Torsor R G) : Algebra ℚ T :=
  Algebra.compHom T (algebraMap ℚ R)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
