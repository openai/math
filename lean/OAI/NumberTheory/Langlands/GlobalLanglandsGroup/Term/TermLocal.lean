module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermSlice
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.Terms
public import OAI.NumberTheory.Langlands.Blocks.Refine
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.TensorTotal
import OAI.Analysis.Langlands.TotalSets
import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.AdelicIwasawa

/-!
# Consequences of a packet at one place

Normalized exponents for **lower** induction, with signs chosen to
ultimately obtain a map *from* induction (or the support that would
correspond).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

open HilbRep _root_.NumberField
open scoped InnerProductSpace

namespace Packet

open Analysis.Langlands

variable (p : Packet π s)

abbrev out := tensor (fun i => (p.τ i).rep)

abbrev localOut (v : Place F) := tensor (fun i => ((p.τ i).loc v).rep)

lemma out_unitary : p.out.Unitary := unitary_tensor _ fun i => (p.τ i).unitary

lemma local_unitary (v) : (p.localOut v).Unitary :=
  unitary_tensor _ fun i => ((p.τ i).loc v).unitary

def b (i : ι) : ℝ := -(s.deltaExponent i : ℝ) / 2 - p.c i


lemma exponents (v : Place F) (g : ∀ i, MGL (s.size i) v.Comp) :
    (∏ i, nu (p.c i) (single v (g i))) =
      (↑((√(s.delta g))⁻¹) : ℂ) * ∏ i, nu (-(p.b i : ℂ)) (g i) := by
  rw [s.delta_exponents, Real.sqrt_prod _ (fun i _ => zpow_nonneg (detNorm_pos (g i)).le _),
    ← Finset.prod_inv_distrib, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : 0 ≤ detNorm (g i) := (detNorm_pos _).le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul h, ← Real.rpow_neg h,
    Complex.ofReal_cpow h, ← nu_apply, ← nu_add, nu_apply, detNorm_single, nu_apply]
  congr 1
  unfold b
  push_cast
  ring

lemma exists_slice [HasFlath] (v : Place F) (z : p.out) (hz : z ≠ 0) :
    ∃ P : p.out →L[ℂ] p.localOut v, P z ≠ 0 ∧
      ∀ g y, P (p.out.ρ (fun i => single v (g i)) y) = (p.localOut v).ρ g (P y) := by
  classical
  let d i := (HasFlath.data (p.τ i).base).some
  let τ i := (p.τ i).rep
  let τv i := ((p.τ i).loc v).rep
  let r (x : ∀ i, (p.τ i).loc.Vectors) : p.out :=
    tensorPure τ (fun i => (d i).pure (x i))
  obtain ⟨x, hx⟩ : ∃ x, ⟪r x, z⟫_ℂ ≠ 0 := by
    by_contra! h
    have hd := HilbTensor.dense_pure_of_total _ fun i => (d i).dense_pure
    exact hz (ext_inner_of_total_left r hd fun x => by rw [h, inner_zero_right])
  let S (i) : τv i →L[ℂ] τ i := (d i).slice (x i) v
  let P : p.localOut v →L[ℂ] p.out := HilbTensor.map S
  have h a : P (tensorPure τv a) = tensorPure τ (fun i => S i (a i)) :=
    HilbTensor.map_pure S a
  refine ⟨P.adjoint, fun he => hx ?_, fun g y => ?_⟩
  · have ha : P (tensorPure τv (fun i => x i v)) = r x := by
      rw [h]
      refine congrArg (tensorPure τ) (funext fun i => ?_)
      exact ((d i).slice_apply _ _ _).trans (congrArg (d i).pure (Function.update_eq_self ..))
    rw [← ha, ← ContinuousLinearMap.adjoint_inner_right, he, inner_zero_right]
  refine ext_inner_of_total_left _ (dense_tensorPure τv) fun a => ?_
  rw [(p.local_unitary _).inner_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    p.out_unitary.inner_right, h, ρ_tensorPure, ρ_tensorPure, h]
  have hS i : S i ((τv i).ρ ((g⁻¹) i) (a i)) =
      (τ i).ρ (single v (g i))⁻¹ (S i (a i)) := by
    rw [← map_inv]
    exact (d i).slice_ρ ..
  exact congrArg (fun y' => ⟪tensorPure τ y', y⟫_ℂ) (funext fun i => (hS i).symm)

structure Equivariant (v : Place F) {X : Type} (act : MGL n v.Comp → X → X)
    (T : X → p.localOut v) : Prop where
  ne : ∃ x, T x ≠ 0
  unip (u) : u ∈ s.lowerUnipotent v.Comp → ∀ x, T (act u x) = T x
  levi (g x) : T (act (s.block g) x) =
    (↑((√(s.delta g))⁻¹) : ℂ) • (∏ i, nu (-(p.b i : ℂ)) (g i)) • (p.localOut v).ρ g (T x)

variable [HasFlath]

lemma project (v : Place F) {X : Type} (act : MGL n v.Comp → X → X) (j : X → π.ASmooth)
    (hj : ∀ g x, j (act g x) = π.aρ (single v g) (j x)) (hn : ∃ x, p.T (j x) ≠ 0) :
    ∃ P : p.out →L[ℂ] p.localOut v, p.Equivariant v act (fun x => P (p.T (j x))) := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨P, hP, he⟩ := p.exists_slice v _ hx
  refine ⟨P, ⟨x, hP⟩, ?_, ?_⟩
  · intro u hu x
    rw [hj, p.unip _ ((s.single_mem_lowerUnipotent _ _).mpr hu)]
  · intro g x
    rw [hj, s.single_block, p.levi, map_smul, he, smul_smul, p.exponents]

section

variable [HaveAutoApprox] {σ : HilbDual (MGL n (Adele F))}

lemma local_finite (p : Packet σ.rep s) (v : FinPlace F) :
    ∃ T : (σ.loc v).rep.sm →ₗ[ℂ] p.localOut v,
      p.Equivariant v (fun g x => (σ.loc v).rep.sm.ρ g x) T := by
  obtain ⟨j, hj, hn⟩ := slice_finite p.T p.continuous p.ne v
  obtain ⟨P, hP⟩ := p.project v (fun g x => (σ.loc v).rep.sm.ρ g x) j hj hn
  exact ⟨P.toLinearMap.comp (p.T.comp j), hP⟩

lemma local_arch (p : Packet σ.rep s) (v : InfinitePlace F) :
    ∃ T : (σ.loc v).rep.Smooth →L[ℂ] p.localOut v,
      p.Equivariant v (fun g x => (σ.loc v).rep.sρ g x) T := by
  obtain ⟨m, hm, j, hj, hn⟩ := slice_arch p.T p.continuous p.ne v
  obtain ⟨P, hP⟩ := p.project v (fun g x => (σ.loc v).rep.sρ g x) (fun x => (j x).val) hj hn
  let T : σ.rep.aLevel m →L[ℂ] p.out :=
    ⟨p.T.comp (σ.rep.aLevel m).subtype, p.continuous m hm⟩
  exact ⟨P.comp (T.comp j), hP⟩

end

end Packet

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
