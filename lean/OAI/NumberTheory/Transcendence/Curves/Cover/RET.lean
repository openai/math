module

public import OAI.NumberTheory.Transcendence.Curves.Basic
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Riemann existence for finite covers: interface

We will prove `A.isCoveringMap ι` (in a separate file). `Cover.RET`
below gives our Riemann existence claims.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}

def proj (A : Cover L) (ι : k →+* ℂ) (p : A.Pt ι) : U (L.poles ι) :=
  ⟨A.z p, A.z_notMem_poles p⟩

section

variable (A : Cover L) (ι : k →+* ℂ)

@[simp] theorem coe_proj (p : A.Pt ι) : (A.proj ι p : ℂ) = A.z p := rfl

@[fun_prop] theorem continuous_proj : Continuous (A.proj ι) :=
  Continuous.subtype_mk (A.continuous_z ι) _

def projFiber (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}) ≃ A.Fiber ι x.val :=
  Equiv.subtypeEquiv (Equiv.refl _) fun _ => Subtype.ext_iff

theorem finite_fiber_proj (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (A.projFiber ι x).symm)

theorem card_fiber_proj (x : U (L.poles ι)) :
    Nat.card (A.proj ι ⁻¹' {x}) = A.deg := by
  rw [Nat.card_congr (A.projFiber ι x), Nat.card_eq_fintype_card]
  exact A.card_fiber (mt (L.mem_poles ..).mpr x.property)

theorem surjective_proj (h : 0 < A.deg) : Function.Surjective (A.proj ι) := by
  intro x
  rw [← A.card_fiber_proj ι x] at h
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1

variable {A ι}
variable {B : Cover L}

@[simp] theorem proj_pull (f : A →ₐ[L.R] B) (p : B.Pt ι) :
    A.proj ι (pull f p) = B.proj ι p :=
  Subtype.ext (z_pull f p)

theorem pull_injective (ι : k →+* ℂ) :
    Function.Injective (fun f : A →ₐ[L.R] B => pull f (ι := ι)) := by
  intro f g e
  exact DFunLike.ext _ _ fun a => B.pt_ext ι fun p =>
    DFunLike.congr_fun (congrFun e p) a

end

/-- Algebraicity of clopens, also with descent to an algebraically
closed field. -/
class Clopen : Prop where
  exists_idempotent {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) (S : Set (A.Pt ι)) (h : IsClopen S) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ p : A.Pt ι, p a = 1 ↔ p ∈ S

class RET : Prop where
  /-- Full faithfulness. -/
  full {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A B : Cover L}
    {ι : k →+* ℂ}
    (g : B.Pt ι → A.Pt ι) (hc : Continuous g) (hg : ∀ p, A.z (g p) = B.z p) :
    ∃! f : A →ₐ[L.R] B, pull f = g
  /-- Essential surjectivity, after *some* finite extension. -/
  ess_surj_finite {k : Type} [Field k] [Algebra k ℂ]
    (L : Line k) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles (algebraMap k ℂ))) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ K : IntermediateField k ℂ, FiniteDimensional k K ∧
    ∃ A : Cover (L.map (algebraMap k K)), ∃ e : X ≃ₜ A.Pt (algebraMap K ℂ),
      ∀ x, A.z (e x) = p x

namespace RET
variable [RET]

theorem ess_surj [IsAlgClosed k]
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ e : X ≃ₜ A.Pt ι, ∀ x, A.proj ι (e x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  let f : K →ₐ[k] k := IsAlgClosed.lift
  have hι : ι.comp f.toRingHom = algebraMap K ℂ := by
    apply DFunLike.ext
    intro x
    have : algebraMap k K (f x) = x := f.injective (f.commutes _)
    exact congrArg (algebraMap K ℂ) this
  have hL : Line.Change f.toRingHom (L.map (algebraMap k K)) L :=
    ⟨by simp [Line.map, Polynomial.map_map]⟩
  exact ⟨_, e.trans ((A.changeTo hL).homeo hι).symm,
    fun x => Subtype.ext (((A.changeTo hL).z_homeo_symm hι _).trans (he x))⟩

theorem cofinal
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ f : X → A.Pt ι, Continuous f ∧ Function.Injective f ∧
      ∀ x, A.proj ι (f x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  have : CharZero k := ι.charZero
  let hL := L.change (algebraMap k K)
  exact ⟨A.restrict hL, A.restrictPt hL (ι := algebraMap K ℂ) ∘ e,
    (A.continuous_restrictPt hL).comp e.continuous,
    (A.injective_restrictPt hL).comp e.injective,
    fun x => Subtype.ext ((A.z_restrictPt hL _).trans (he x))⟩

end RET

section
variable {A B C : Cover L} {ι : k →+* ℂ}

private theorem pull_id (p : A.Pt ι) : pull (AlgHom.id L.R A) p = p := rfl

private theorem pull_comp (f : B →ₐ[L.R] C) (g : A →ₐ[L.R] B) (p : C.Pt ι) :
    pull (f.comp g) p = pull g (pull f p) := rfl

theorem exists_equiv_of_full (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p)
    (full : ∀ {A B : Cover L} (g : B.Pt ι → A.Pt ι), Continuous g →
      (∀ p, A.z (g p) = B.z p) → ∃ f : A →ₐ[L.R] B, pull f = g) :
    ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e := by
  obtain ⟨f,hf⟩ := full e e.continuous hz
  obtain ⟨g,hg⟩ := full e.symm e.symm.continuous (fun p => by rw [← hz, e.apply_symm_apply])
  exact ⟨AlgEquiv.ofAlgHom f g
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf]))
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf])), hf⟩

theorem RET.exists_equiv [RET] [IsAlgClosed k] (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p) : ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e :=
  exists_equiv_of_full e hz fun g hc hg => (RET.full g hc hg).exists

end

end OAI.NumberTheory.Transcendence.Curves.Cover
