module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XBetti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Reading Betti classes on a lattice

Package the evaluation isomorphism H¹ ≅ Hom(Λ, coeff). API
for rationalization, naturality and frames.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Cell
variable {S : Scheme.{0}}
variable {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℚ V]

/-- Identify H¹ with evaluation on a lattice, with rationalization via `j`. -/
structure BettiRule (s : S.pt ℂ) (X : Cell (SFT S)) (j : L →ₗ[ℤ] V) where
  baseChange : IsBaseChange ℚ j
  Z {R : Type} [Ring R] : X.HB s R 1 ≃ₗ[R] (L →ₗ[ℤ] R)
  Z_post {R T : Type} [Ring R] [Ring T] (f : R →+ T) (c : X.HB s R 1) (x : L) :
    Z (X.postS (SFT.anFunctor s) 1 f c) x = f (Z c x)

namespace BettiRule

variable {s : S.pt ℂ} {X Y : Cell (SFT S)} {j : L →ₗ[ℤ] V}
  {R T : Type} [Ring R] [Ring T] (r : BettiRule s X j)

/-- Evaluate on the rational lattice. -/
def Q [Algebra ℚ R] : X.HB s R 1 ≃ₗ[R] (V →ₗ[ℚ] R) :=
  (r.Z.toAddEquiv.trans (latticeHomQ r.baseChange)).toLinearEquiv (by
    intro a c
    refine r.baseChange.algHom_ext _ _ fun x => ?_
    change latticeHomQ _ (r.Z (a • c)) (j x) =
      a • latticeHomQ _ (r.Z c) (j x)
    rw [latticeHomQ_apply, latticeHomQ_apply, map_smul, LinearMap.smul_apply])

lemma Q_inc [Algebra ℚ R] (c : X.HB s R 1) (x : L) :
    r.Q c (j x) = r.Z c x :=
  latticeHomQ_apply r.baseChange (r.Z c) x

lemma Q_post [Algebra ℚ R] [Algebra ℚ T]
    (f : R →+ T) (c : X.HB s R 1) (x : V) :
    r.Q (X.postS (SFT.anFunctor s) 1 f c) x = f (r.Q c x) :=
  LinearMap.congr_fun (r.baseChange.algHom_ext _
    (f.toRatLinearMap.comp (r.Q c)) fun _ => by
      rw [LinearMap.comp_apply, Q_inc, Q_inc, Z_post]; rfl) x

/-! ### Naturality -/

section
variable {L' V' : Type*} [AddCommGroup L'] [AddCommGroup V'] [Module ℚ V']
  {j' : L' →ₗ[ℤ] V'} (r' : BettiRule s Y j')

/-- Compatibility with pullback: d computes the induced map on lattices. -/
def Comm (f : X ⟶ Y) (d : L →ₗ[ℤ] L') : Prop :=
  ∀ {R : Type} [Ring R] (c : Y.HB s R 1) (x : L),
    r.Z (pullB s R 1 f c) x = r'.Z c (d x)

variable {r r'} {f : X ⟶ Y} {d : L →ₗ[ℤ] L'}

lemma Comm.Q [Algebra ℚ R] (h : r.Comm r' f d)
    (D : V →ₗ[ℚ] V') (hD : ∀ x, D (j x) = j' (d x))
    (c : Y.HB s R 1) (x : V) :
    r.Q (pullB s R 1 f c) x = r'.Q c (D x) :=
  LinearMap.congr_fun (r.baseChange.algHom_ext _
    ((r'.Q c).comp D) fun _ => by
      rw [LinearMap.comp_apply, hD, Q_inc, Q_inc, h]) x

lemma Comm.bijective (h : r.Comm r' f d) (hd : Function.Bijective d) :
    Function.Bijective (pullB s R 1 f) := by
  constructor
  · intro c c' he
    refine r'.Z.injective (LinearMap.ext fun y => ?_)
    obtain ⟨x,rfl⟩ := hd.2 y
    rw [← h, ← h, he]
  · intro b
    let e := LinearEquiv.ofBijective d hd
    refine ⟨r'.Z.symm ((r.Z b).comp e.symm.toLinearMap),
      r.Z.injective (LinearMap.ext fun x => ?_)⟩
    rw [h, LinearEquiv.apply_symm_apply]
    exact congrArg _ (e.symm_apply_apply x)

end

/-! ### Dual frames -/

open Module
variable {ι : Type*} [DecidableEq ι] [Finite ι]

/-- The dual basis on cohomology. -/
def basis (b : Basis ι ℚ V) : Basis ι ℚ (X.HB s ℚ 1) :=
  b.dualBasis.map r.Q.symm

lemma Q_basis (b : Basis ι ℚ V) (i : ι) :
    r.Q (r.basis b i) = b.dualBasis i := by
  simp [basis]

lemma Q_basis_apply (b : Basis ι ℚ V) (i : ι) (x : V) :
    r.Q (r.basis b i) x = b.repr x i := by
  rw [Q_basis, Basis.dualBasis_apply]

lemma basis_repr (b : Basis ι ℚ V) (c : X.HB s ℚ 1) (i : ι) :
    (r.basis b).repr c i = r.Q c (b i) :=
  b.dualBasis_repr (r.Q c) i

lemma dualFrame_surjective {K U W : Type*} [Field K] [AddCommGroup U] [AddCommGroup W]
    [Module K U] [Module K W] [Module.Finite K U] (e : W ≃ₗ[K] Dual K U) :
    Function.Surjective (fun b : Basis ι K U => b.dualBasis.map e.symm) := by
  intro w
  let d := w.map e
  refine ⟨d.dualBasis.map (evalEquiv K U).symm, ?_⟩
  refine DFunLike.ext _ _ fun i => e.injective ?_
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  rw [Basis.dualBasis_apply, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Basis.dualBasis_repr]
  change d i x = _
  rw [show d i = e (w i) by simp [d]]

lemma basis_surjective [Module.Finite ℚ V] :
    Function.Surjective (r.basis (ι := ι)) :=
  dualFrame_surjective r.Q

end BettiRule

end OAI.NumberTheory.Transcendence.AGp
