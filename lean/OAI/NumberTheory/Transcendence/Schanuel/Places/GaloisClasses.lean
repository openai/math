module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.OrbitHull
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Exponential.CM.Basis
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# Separating embeddings

Pairing an integral basis with its scaled trace-dual basis detects when two embeddings agree on
a finite extension of ℚ. For a finite tuple of complex numbers we use a field of definition of
its algebraic locus.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

open Groups Module

@[expose] public section

structure Tags where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  emit : J → ℂ
  read : J → ℂ
  emit_int : ∀ j, IsIntegral ℤ (emit j)
  read_int : ∀ j, IsIntegral ℤ (read j)
  bounded : ∃ C : ℝ, ∀ (σ : Arch) (j : J), ‖σ (emit j)‖ ≤ C
  d : ℕ
  dpos : 0 < d
  diagonal : read ⬝ᵥ emit = d
  choices : ∀ σ τ : Arch, (σ ∘ read) ⬝ᵥ (τ ∘ emit) ≠ 0 →
    (σ ∘ read) ⬝ᵥ (τ ∘ emit) = d

attribute [instance] Tags.fin Tags.ne

def Tags.Pair (t : Tags) (σ τ : Arch) : Prop :=
  (σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit) ≠ 0

end

open NumberField

lemma of_field (E : Type) [Field E] [NumberField E] (i : E →+* ℂ) :
    ∃ t : Tags, ∀ σ τ : Arch, t.Pair σ τ → ∀ x, σ (i x) = τ (i x) := by
  classical
  let J := Free.ChooseBasisIndex ℤ (RingOfIntegers E)
  let b : Basis J ℚ E := integralBasis E
  obtain ⟨d,dp,-,bd⟩ := Arith.Place.exists_denominator b.traceDual (Set.finite_range _)
  let read j := i (d * b.traceDual j)
  let emit := i ∘ b
  let ext (σ : Arch) := σ.toRingEquiv.toRingHom.comp i
  have e (σ τ : Arch) : (σ ∘ read) ⬝ᵥ (τ ∘ emit) =
      if ext τ = ext σ then (d:ℂ) else 0 := by
    have h : σ ∘ read = (d:ℂ) • (ext σ ∘ b.traceDual) := by
      funext j; simp [read, ext]
    rw [h, show τ ∘ emit = ext τ ∘ b from rfl, smul_dotProduct,
      Exponential.dotProduct_embeddings_traceDual]
    split <;> simp
  have glue (σ τ : Arch) (h : (σ ∘ read) ⬝ᵥ (τ ∘ emit) ≠ 0) :
      ext τ = ext σ :=
    by_contradiction fun ne => h ((e σ τ).trans (ite_eq_right ne))
  refine ⟨{
    J := J
    emit := emit
    read := read
    emit_int := ?_
    read_int := fun j => (bd j).map i.toIntAlgHom
    bounded := ?_
    d := d
    dpos := dp
    diagonal := (e 1 1).trans (ite_eq_left rfl)
    choices := fun σ τ h => (e σ τ).trans (ite_eq_left (glue σ τ h)) },
    fun σ τ h x => DFunLike.congr_fun (glue σ τ h).symm x⟩
  · intro j
    have int : IsIntegral ℤ (b j) := by
      rw [show b j = _ from integralBasis_apply E j]
      exact ((RingOfIntegers.basis E) j).property
    exact int.map i.toIntAlgHom
  · obtain ⟨C,h⟩ := (Set.finite_range
      (fun p : (E →+* ℂ) × J => ‖p.1 (b p.2)‖)).bddAbove
    exact ⟨C, fun σ j => h ⟨(ext σ,j),rfl⟩⟩

/-- On the given tuple, τ can be replaced by σ after an element of
Aut(ℂ/Qbar), as long as tags at σ and τ pair nontrivially. -/
public theorem tagged [Finite X] (x : X → ℂ) :
    ∃ t : Tags, ∀ σ τ : Arch, t.Pair σ τ →
      ∃ g : Arch, Fix g ∧ ∀ i, σ (g (x i)) = τ (x i) := by
  obtain ⟨E,fd,e⟩ := exists_zClosureOver_finite ℚ qbar {x}
  let := NumberField.of_module_finite ℚ E
  obtain ⟨t,tag⟩ := of_field E (algebraMap E ℂ)
  refine ⟨t, fun σ τ h => ?_⟩
  let k := (τ.trans σ.symm).toRingEquiv
  have fixes : Fixes k E := fun z => (σ.symm_apply_eq).mpr (tag σ τ h z).symm
  have same := (zClosureOver_singleton_eq_of_twist (x := x) fixes).trans e
  have comp := (zIrreducible_singleton (x := twist k x)).isComponent_zClosureOver E qbar
  rw [same] at comp
  have eq := comp.eq (zIrreducible_zClosureOver_singleton x) (fun _ => id) comp.subset
  obtain ⟨g,hg,gx⟩ := zClosureOver_singleton_eq_iff.mp eq.symm
  exact ⟨{ g with commutes' := by simp }, fun _ hz => hg ⟨_,hz⟩,
    fun i => σ.eq_symm_apply.mp (congrFun gx i)⟩

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
