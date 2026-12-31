module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
# Isotypic sums in arbitrary representations

The evaluation map on the sum of `X ⊗ Hom(X,ρ)` is injective for
simple `X` of different types over an algebraically closed field,
by simultaneous density.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

open Langlands Langlands.FRep
open scoped _root_.TensorProduct DirectSum MonoidAlgebra
open Classical

variable {k : Type} [Field k] {G I V W : Type*} [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V)

section

variable (X : FRep k G)

def modeEval : X ⊗[k] (X.ρ.IntertwiningMap ρ) →ₗ[k] V :=
  TensorProduct.lift (IntertwiningMap.toLinearMapl ..).flip

@[simp] lemma modeEval_tmul (x f) : ρ.modeEval X (x ⊗ₜ[k] f) = f x := rfl

private lemma modeAlg (a : k[G]) (x : X) (f : X.ρ.IntertwiningMap ρ) :
    ρ.asAlgebraHom a (f x) = f (X.ρ.asAlgebraHom a x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [asAlgebraHom_of, asAlgebraHom_of, f.isIntertwining]
  | add _ _ ha hb => simp [ha,hb]
  | smul _ _ ha => simp [ha]

lemma modeEval_injective [IsAlgClosed k] (h : X.Simple) :
    Function.Injective (ρ.modeEval X) := by
  rw [injective_iff_map_eq_zero]
  intro z
  let b := Module.finBasis k X
  obtain ⟨f,rfl⟩ : ∃ f : _ → X.ρ.IntertwiningMap ρ, ∑ j, b j ⊗ₜ[k] f j = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x f =>
      refine ⟨fun j => (b.repr x j) • f, ?_⟩
      simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add _ _ ih jh =>
      obtain ⟨f,rfl⟩ := ih
      obtain ⟨g,rfl⟩ := jh
      exact ⟨fun j => f j + g j, by rw [← Finset.sum_add_distrib]; simp [TensorProduct.tmul_add]⟩
  intro hz
  simp only [map_sum, modeEval_tmul] at hz
  apply Finset.sum_eq_zero
  intro i _
  have hf : f i = 0 := by
    apply DFunLike.ext
    intro x
    obtain ⟨a,ha⟩ := h.density ((b.coord i).smulRight x)
    replace hz := congrArg (ρ.asAlgebraHom a) hz
    simp_rw [map_sum, modeAlg, ha] at hz
    simpa [Finsupp.single_apply, ite_smul, apply_ite] using hz
  rw [hf, TensorProduct.tmul_zero]

private lemma asAlgebra_modeEval (a : k[G]) (c : k)
    (ha : X.ρ.asAlgebraHom a = c • LinearMap.id) (z) :
    ρ.asAlgebraHom a (ρ.modeEval X z) = c • ρ.modeEval X z := by
  induction z using TensorProduct.inductionOn with
  | tmul x f => simp [modeAlg, ha]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, smul_add]

end

variable (A : I → FRep k G)

/-- Evaluation on isotypic modes. -/
def modesEval :
    (⨁ i, (A i) ⊗[k] (A i).ρ.IntertwiningMap ρ) →ₗ[k] V :=
  DirectSum.toModule k _ _ fun i => ρ.modeEval (A i)

lemma modesEval_of [d : DecidableEq I] (i z) :
    ρ.modesEval A (DirectSum.of _ i z) = ρ.modeEval (A i) z := by
  have e : d = fun i j => propDecidable (i=j) := Subsingleton.elim ..
  subst d
  exact DirectSum.toModule_lof ..

lemma modesEval_injective [IsAlgClosed k]
    (hs : ∀ i, (A i).Simple) (hn : Pairwise fun i j => ¬ (A i).Iso (A j)) :
    Function.Injective (ρ.modesEval A) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [← DirectSum.sum_support_of z, map_sum] at hz
  simp_rw [modesEval_of] at hz
  refine DFinsupp.ext fun i => ?_
  by_contra h
  have hi : i ∈ z.support := DFinsupp.mem_support_iff.mpr h
  let p (j : I) : k := if i = j then 1 else 0
  obtain ⟨a,ha⟩ := density_simple_algClosed (fun j : z.support => A j) (fun _ => hs _)
      (fun _ _ h => hn (fun e => h (Subtype.ext e))) (fun j => p j • LinearMap.id)
  replace hz := congrArg (ρ.asAlgebraHom a) hz
  rw [map_sum, Finset.sum_eq_single_of_mem i hi, map_zero] at hz
  · rw [asAlgebra_modeEval _ _ _ _ (ha ⟨i,hi⟩)] at hz
    exact h (ρ.modeEval_injective _ (hs i) (by simpa [p] using hz))
  · intro j hj he
    rw [asAlgebra_modeEval _ _ _ _ (ha ⟨j,hj⟩)]
    simp [p, he.symm]

variable {ρ A} {σ : Representation k G W}

abbrev Modes (ρ : Representation k G V) (A : I → FRep k G) : Prop :=
  Function.Bijective (ρ.modesEval A)

namespace Modes

variable (h : ρ.Modes A)
include h

lemma induction {P : V → Prop} (zero : P 0) (add : ∀ v w, P v → P w → P (v+w))
    (single : ∀ i (f : (A i).ρ.IntertwiningMap ρ) x, P (f x)) (v) : P v := by
  obtain ⟨z,rfl⟩ := h.2 v
  induction z using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh
  | of i y =>
    rw [modesEval_of]
    induction y using TensorProduct.inductionOn with
    | tmul x f => exact single _ f x
    | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh

theorem exists_intertwiner
    (l : ∀ i, (A i).ρ.IntertwiningMap ρ →ₗ[k] (A i).ρ.IntertwiningMap σ) :
    ∃ m : ρ.IntertwiningMap σ, ∀ i (f : (A i).ρ.IntertwiningMap ρ) x, m (f x) = l i f x := by
  let p := DirectSum.toModule k I W (fun i => σ.modeEval (A i) ∘ₗ (l i).lTensor _)
  let e := LinearEquiv.ofBijective _ h
  let m := p ∘ₗ e.symm.toLinearMap
  have hm (i) (f : (A i).ρ.IntertwiningMap ρ) (x) : m (f x) = l i f x := by
    change p (e.symm _) = _
    rw [← show e (DirectSum.lof k _ _ i (x ⊗ₜ[k] f)) = f x from
      ρ.modesEval_of A i _, e.symm_apply_apply]
    simp [p]
  refine ⟨⟨m, fun g => LinearMap.ext fun v => ?_⟩, hm⟩
  change m (ρ g v) = σ g (m v)
  induction v using h.induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | single i f x => rw [← f.isIntertwining, hm, (l i f).isIntertwining, hm]

theorem exists_equiv (s : σ.Modes A)
    (e : ∀ i, (A i).ρ.IntertwiningMap ρ ≃ₗ[k] (A i).ρ.IntertwiningMap σ) :
    ∃ m : ρ.Equiv σ, ∀ i (f : (A i).ρ.IntertwiningMap ρ) x, m (f x) = e i f x := by
  obtain ⟨m,hm⟩ := h.exists_intertwiner (fun i => (e i).toLinearMap)
  obtain ⟨n,hn⟩ := s.exists_intertwiner (fun i => (e i).symm.toLinearMap)
  have hl : Function.LeftInverse n m := fun v => by
    induction v using h.induction with
    | zero => simp
    | add _ _ ih jh => simp [ih, jh]
    | single i f x => rw [hm, hn]; simp
  have hr : Function.RightInverse n m := fun w => by
    induction w using s.induction with
    | zero => simp
    | add _ _ ih jh => simp [ih, jh]
    | single i f x => rw [hn, hm]; simp
  exact ⟨m.ofBijective ⟨hl.injective,hr.surjective⟩, hm⟩

end Modes
end OAI.NumberTheory.Langlands.Representation

