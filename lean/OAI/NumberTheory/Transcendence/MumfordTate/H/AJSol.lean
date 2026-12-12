module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Basic operations on Abel–Jacobi solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Function ContinuousH1

section

variable {p : Nat.Primes} {T : Type*} [TopologicalSpace T]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ_[p] M] [Module ℤ_[p] N]
  [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] N] [Module.Finite ℤ_[p] N]

lemma mContinuous_of_comp_injective (i : M →ₗ[ℤ_[p]] N) (hi : Injective i) {d : T → M}
    (h : MContinuous ℤ_[p] (fun t => i (d t))) : MContinuous ℤ_[p] d := by
  let := moduleTopology ℤ_[p] M
  have := ModuleTopology.continuousAdd ℤ_[p] M
  have : CompactSpace M := by
    obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ_[p] M
    exact hf.compactSpace (IsModuleTopology.continuous_of_linearMap f)
  let e := (Module.finBasis ℤ_[p] N).equivFun
  have he := (IsModuleTopology.continuous_of_linearMap
    (e.toLinearMap ∘ₗ i)).isClosedEmbedding (e.injective.comp hi)
  exact he.isInducing.continuous_iff.mpr
    (MContinuous.iff.mp (h.map e.toLinearMap))

end

namespace EtSpace

variable {p : Nat.Primes} {Γ Δ : Type} [Group Γ] [Group Δ]
  {B V W : EtSpace Γ p} {B' : EtSpace Δ p}

lemma qmap_injective {i : B.M →ₗ[ℤ_[p]] B'.M} (hi : Injective i) :
    Injective (B.qmap B' i) := by
  rw [injective_iff_map_eq_zero, B.q_surjective.forall]
  intro x h
  rw [qmap_q] at h
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, hi ?_⟩
  change i ((a : ℤ_[p]) • x) = _
  rw [map_smul, map_zero]
  exact ha

variable [TopologicalSpace Γ] [TopologicalSpace Δ]

lemma Good.free (h : B.Good) : Module.Free ℤ_[p] B.Λ :=
  have := h.finite
  Module.free_of_finite_type_torsion_free'

variable {i : B.M →ₗ[ℤ_[p]] V.M}

lemma sol_exists (hB : B.Good) (hV : V.Good) (hi : Injective i)
    (ic : ∀ g x, i (B.ρ g x) = V.ρ g (i x))
    (u : V.M) (hu : ∀ g, V.ρ g u - u ∈ i.range) :
    ∃ y, B.Sol V i u y := by
  choose d hd using hu
  have coc (g h) : d (g * h) = d g + B.ρ g (d h) := hi (by
    rw [hd, map_add, hd, ic, hd, map_sub, map_mul, Module.End.mul_apply]; abel)
  have mem : (fun g => B.q (d g)) ∈ cocycles B.ρΛ := by
    refine ⟨?_, fun g h => by simp only [coc, map_add, ρΛ_q]⟩
    have := hB.finite
    have := hV.finite
    have := hV.free
    apply mContinuous_of_comp_injective _ (qmap_injective hi)
    simp only [qmap_q, hd, map_sub, ← ρΛ_q]
    exact (hV.continuous _).sub (.const _)
  exact ⟨_, d, hd, mem, rfl⟩

variable {u v : V.M} {y z : B.H1}

lemma Sol.sub (h : B.Sol V i u y) (h' : B.Sol V i v z) :
    B.Sol V i (u - v) (y - z) := by
  obtain ⟨d,hd,m,rfl⟩ := h
  obtain ⟨e,he,n,rfl⟩ := h'
  refine ⟨fun g => d g - e g, fun g => ?_, ?_⟩
  · dsimp only
    rw [map_sub, hd, he, map_sub]; abel
  · simp only [map_sub]
    exact ⟨(cocycles B.ρΛ).sub_mem m n, (ContinuousH1.mk B.ρΛ).map_sub ⟨_, m⟩ ⟨_, n⟩⟩

lemma Sol.vanish (h : B.Sol V i u y) (hi : Injective i)
    (ic : ∀ g x, i (B.ρ g x) = V.ρ g (i x))
    (hu : u ∈ i.range) : y = 0 := by
  obtain ⟨d,hd,_,rfl⟩ := h
  obtain ⟨x,rfl⟩ := hu
  rw [mk_eq_zero]
  refine ⟨B.q x, fun g => ?_⟩
  rw [ρΛ_q, ← map_sub]
  exact congrArg B.q (hi (by rw [map_sub, hd, ic]))

lemma fixed_sol (hu : ∀ g, V.ρ g u = u) : B.Sol V i u 0 := by
  refine ⟨fun _ => 0, by simp [hu], ?_⟩
  simp only [map_zero]
  exact ⟨(cocycles B.ρΛ).zero_mem, map_zero (ContinuousH1.mk _)⟩

lemma Sol.pull (h : B.Sol V i u y)
    (f : V.M →ₗ[ℤ_[p]] W.M) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x))
    (j : B.M →ₗ[ℤ_[p]] W.M) (hj : ∀ x, f (i x) = j x) :
    B.Sol W j (f u) y := by
  obtain ⟨d,hd,m⟩ := h
  exact ⟨d, fun g => by rw [← hj, hd, map_sub, hf], m⟩

section ChangeModel

structure Transport (B : EtSpace Γ p) (B' : EtSpace Δ p) where
  φ : Δ →* Γ
  t : B.M →ₗ[ℤ_[p]] B'.M
  comm : ∀ g x, t (B.ρ (φ g) x) = B'.ρ g (t x)
  continuous_φ : Continuous φ

variable (b : Transport B B')

def Transport.Λ : ActionMap B.ρΛ B'.ρΛ (RingHom.id _) where
  φ := b.φ
  L := B.qmap B' b.t
  comm g x := by
    obtain ⟨x,rfl⟩ := B.q_surjective x
    simp [qmap_q, ρΛ_q, b.comm]
  continuous_φ := b.continuous_φ
  continuous_σ := continuous_id

variable {V' : EtSpace Δ p}

lemma Sol.transport (h : B.Sol V i u y)
    (f : V.M →ₗ[ℤ_[p]] V'.M) (hf : ∀ g x, f (V.ρ (b.φ g) x) = V'.ρ g (f x))
    (j : B'.M →ₗ[ℤ_[p]] V'.M) (hj : ∀ x, f (i x) = j (b.t x)) :
    B'.Sol V' j (f u) (b.Λ.map y) := by
  obtain ⟨d,hd,m,rfl⟩ := h
  refine ⟨fun g => b.t (d (b.φ g)), fun g => ?_, (b.Λ.Z ⟨_,m⟩).prop, rfl⟩
  simp only [← hj, hd, map_sub, hf]

end ChangeModel
end EtSpace

namespace ArchSpace

variable {B V W : ArchSpace} {i : B.D →ₗ[ℂ] V.D} {u v : V.M} {y z : B.J}

lemma Sol.sub (h : B.Sol V i u y) (h' : B.Sol V i v z) :
    B.Sol V i (u - v) (y - z) := by
  obtain ⟨d,rfl,m⟩ := h
  obtain ⟨e,rfl,n⟩ := h'
  refine ⟨d-e, map_sub .., ?_⟩
  rw [map_sub, map_sub, sub_sub_sub_comm]
  exact V.F.sub_mem m n

lemma Sol.pull (h : B.Sol V i u y)
    (f : V.D →ₗ[ℂ] W.D) (hf : ∀ x ∈ V.F, f x ∈ W.F)
    (j : B.D →ₗ[ℂ] W.D) (hj : ∀ x, f (i x) = j x)
    (u' : W.M) (hu : f (V.j u) = W.j u') :
    B.Sol W j u' y := by
  obtain ⟨d,rfl,m⟩ := h
  exact ⟨d,rfl,by rw [← hj, ← hu, ← map_sub]; exact hf _ m⟩

end ArchSpace

/-- Descent by subtraction. -/
lemma of_graph {C M : Type*} [AddCommGroup C] [AddCommGroup M] (R : C → M → Prop)
    (sub : ∀ {x x' y y'}, R x y → R x' y' → R (x-x') (y-y'))
    (total : ∀ x, ∃ y, R x y)
    (unique : ∀ y, R 0 y → y = 0) :
    ∃ f : C →ₗ[ℤ] M, ∀ x y, R x y ↔ y = f x := by
  choose f h using total
  have he x y : R x y ↔ y = f x :=
    ⟨fun hy => sub_eq_zero.mp (unique _ (by simpa using sub hy (h x))), (· ▸ h x)⟩
  refine ⟨AddMonoidHom.toIntLinearMap ⟨⟨f, unique _ (h 0)⟩, fun x y => ?_⟩, he⟩
  exact sub_eq_iff_eq_add.mp ((he _ _).mp (by simpa using sub (h (x+y)) (h y)))

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
