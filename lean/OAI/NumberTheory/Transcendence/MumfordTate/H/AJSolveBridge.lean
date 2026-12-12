module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSpace
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Passing finite generation and scalar extension injectivity

For P1 §H-AJ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open TensorProduct Function

variable {E : Type} [AddCommGroup E]

section
variable {F : Nat.Primes → Type*} [∀ p, AddCommMonoid (F p)] [∀ p : Nat.Primes, Module ℤ_[p] (F p)]
  {r : E → (∀ p, F p) → Prop}

/-- Linear relations on the fibers of `r` match. -/
def Matched (r : E → (∀ p, F p) → Prop) : Prop :=
  ∀ (p : Nat.Primes) {ι : Type} [Fintype ι]
    (x : ι → E) (y : ι → ∀ p, F p) (_ : ∀ i, r (x i) (y i)) (c : ι → ℤ_[p]),
    (∑ i, c i ⊗ₜ[ℤ] x i) = 0 ↔ ∑ i, c i • y i p = 0

lemma Matched.zero (hr : Matched r) {x y} (h : r x y) :
    x = 0 ↔ y = 0 := by
  have key (p : Nat.Primes) : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = 0 ↔ y p = 0 := by
    simpa using hr p (ι := Unit) (fun _ => x) (fun _ => y) (fun _ => h) (fun _ => 1)
  exact ⟨fun hx => funext fun p => (key p).mp (by simp [hx]),
    fun hy => eq_zero_of_forall_padic_tmul_zero _ fun p => (key p).mpr (by rw [hy]; rfl)⟩

variable [∀ p, Module ℤ (F p)] [∀ p : Nat.Primes, IsScalarTower ℤ ℤ_[p] (F p)]
  {N : Type*} [AddCommMonoid N] [Module ℤ N]

lemma Matched.transfer (hr : Matched r) (finite : Module.Finite ℤ E)
    (f : ∀ p, N →ₗ[ℤ] F p) (h : ∀ x, ∃ y, r y (fun p => f p x))
    (inj : ∀ x, (∀ p, f p x = 0) → x = 0) :
    Module.Finite ℤ N ∧ ∀ p, Injective ((f p).liftBaseChange ℤ_[p]) := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup ℤ
  let (p : Nat.Primes) : AddCommGroup (F p) := Module.addCommMonoidToAddCommGroup ℤ
  choose g hg using h
  have key (p : Nat.Primes) {ι : Type} [Fintype ι] (x : ι → N) (c : ι → ℤ_[p]) :
      (∑ i, c i ⊗ₜ[ℤ] g (x i)) = 0 ↔ ∑ i, c i • f p (x i) = 0 :=
    hr p _ _ (fun i => hg (x i)) c
  have add (x y) : g (x + y) = g x + g y := by
    apply Eq.symm
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_padic_tmul_zero _ fun p => ?_
    simpa [sub_eq_add_neg, tmul_add, tmul_neg, neg_tmul, Fin.sum_univ_succ, add_assoc] using
      (key p ![x,y,x+y] ![1,1,-1])
  let j : N →ₗ[ℤ] E := {
    toFun := g
    map_add' := add
    map_smul' := fun c x => by
      exact map_intCast_smul (AddMonoidHom.mk' g add) ℤ ℤ c x }
  have ji : Injective j := (injective_iff_map_eq_zero _).mpr fun x hx =>
    inj _ fun p => congrFun ((hr.zero (hg x)).mp hx) p
  refine ⟨.of_injective j ji, fun p => (injective_iff_map_eq_zero _).mpr fun z hz =>
    baseChange_injective ℤ_[p] j ji ?_⟩
  obtain ⟨n,c,x,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  simp only [map_zero, map_sum, LinearMap.liftBaseChange_tmul,
    LinearMap.baseChange_tmul] at hz ⊢
  exact (key _ x c).mpr hz

lemma Matched.subgroup (hr : Matched r) (he : Module.Finite ℤ E)
    (M : Submodule ℤ (∀ p, F p)) (h : ∀ x ∈ M, ∃ y, r y x) :
    Module.Finite ℤ M ∧ ∀ p, Injective (((LinearMap.proj p).comp M.subtype).liftBaseChange ℤ_[p]) :=
  hr.transfer he (fun p => (LinearMap.proj p).comp M.subtype)
    (fun x => h x x.prop) (fun _ hx => Subtype.ext (funext hx))

end

namespace Space
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

lemma solver_of_matched {P : Space Γ → Prop} {B : Space Γ} {r : E → B.H1 → Prop}
    (he : Module.Finite ℤ E) (hr : Matched r)
    (h : ∀ (V : Space Γ), P V → ∀ (i : B.Map V) (u : V.arch.M) (y : B.H1), i.Lift u y →
      ∃ m, r m y ∧ (∃ z, B.arch.Sol V.arch i.d u z) ∧
        (∀ z, B.arch.Sol V.arch i.d u z → (z = 0 ↔ m = 0))) :
    Solver P B where
  solve V hv i u y hy := by
    obtain ⟨m,hm,ex,allz⟩ := h V hv i u y hy
    exact ⟨ex, fun z hz => (allz z hz).trans (hr.zero hm)⟩
  subgroup M hm := by
    have hw (x) (hx : x ∈ M) : ∃ m, r m x := by
      obtain ⟨V,hv,i,u,hu⟩ := hm x hx
      obtain ⟨m,hrm,-⟩ := h V hv i u x hu
      exact ⟨m,hrm⟩
    exact hr.subgroup he M hw

end Space

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
