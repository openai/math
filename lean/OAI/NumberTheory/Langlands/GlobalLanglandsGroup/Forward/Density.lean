module

public import OAI.NumberTheory.Langlands.FRep.PiBoxDefs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Complex.Basic

import OAI.NumberTheory.Langlands.PiBoxBasic
import OAI.NumberTheory.Langlands.PeterWeylDual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-! Peter–Weyl density via external tensors. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Module

variable {ι : Type} [Fintype ι] {G : Type*} [TopologicalSpace G]

local notation "A" => C(ι → G, ℂ)
local notation "B" => C(G, ℂ)

private def M : MultilinearMap ℂ (fun _ : ι ↦ B) A :=
  (MultilinearMap.mkPiAlgebra ℂ ι A).compLinearMap
    (fun i ↦ (ContinuousMap.compCLM ℂ ℂ ⟨fun x : ι → G ↦ x i, continuous_apply i⟩).toLinearMap)

private lemma M_apply (f : ι → B) (g) : M f g = ∏ i, f i (g i) :=
  ContinuousMap.prod_apply Finset.univ
    (fun i ↦ (f i).comp ⟨_, continuous_apply i⟩) g

variable [Group G]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

set_option backward.isDefEq.respectTransparency.types false in
private lemma dense :
    Dense (Submodule.span ℂ (M '' {f : ι → B | ∀ i, f i ∈ trig G}) : Set A) := by
  classical
  let p := Submodule.span ℂ (M '' {f : ι → B | ∀ i, f i ∈ trig G})
  have one : 1 ∈ p :=
    Submodule.subset_span ⟨1, fun _ ↦ one_mem_trig, by ext; simp [M_apply]⟩
  have mul (x y) (hx : x ∈ p) (hy : y ∈ p) : x * y ∈ p := by
    induction hx,hy using Submodule.span_induction₂ with
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
    | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact p.smul_mem _ h
    | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact p.smul_mem _ h
    | mem_mem _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact Submodule.subset_span ⟨a * b, fun i ↦ mul_mem_trig (ha i) (hb i),
        by ext; simp [M_apply, Finset.prod_mul_distrib]⟩
  have st {x} (hx : x ∈ p) : star x ∈ p := by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [star_add]; exact add_mem h h'
    | smul _ _ _ h => rw [star_smul]; exact p.smul_mem _ h
    | mem _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact Submodule.subset_span ⟨star a, fun i ↦ star_mem_trig (ha i),
        by ext; simp [M_apply]⟩
  let q : StarSubalgebra ℂ A := ⟨p.toSubalgebra one mul, st⟩
  suffices sep : q.SeparatesPoints by
    intro f
    change f ∈ q.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints q sep]
    trivial
  intro x y hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨X,hX⟩ := exists_udual_separates hi
  obtain ⟨j,k,h⟩ : ∃ j k, X.ρ (x i) j k ≠ X.ρ (y i) j k := by
    by_contra! he
    exact hX (Matrix.ext he)
  let a : ι → B := Pi.mulSingle i (X.coeff j k)
  have ha l : a l ∈ trig G := by
    unfold a
    obtain rfl|hne := eq_or_ne l i
    · rw [Pi.mulSingle_eq_same]; exact X.urep.coeff_mem_trig j k
    · rw [Pi.mulSingle_eq_of_ne hne]; exact one_mem_trig
  refine ⟨_, ⟨M a, Submodule.subset_span ⟨a,ha,rfl⟩, rfl⟩, ?_⟩
  have eq g : M a g = X.ρ (g i) j k := by
    rw [M_apply, Finset.prod_eq_single i]
    · rw [show a i = X.coeff j k by simp [a]]; rfl
    · intro l _ ne; simp [a, ne]
    · simp
  beta_reduce
  rw [eq,eq]; exact h

open PiTensorProduct

theorem dense_piBox : Dense (Submodule.span ℂ {f : A | ∃ X : ι → FRep ℂ G,
    (∀ i, (X i).Simple) ∧ (∀ i, (X i).IsContinuous) ∧
    ∃ (w : FRep.piBox X) (ℓ : Dual ℂ (FRep.piBox X)),
      ∀ g, f g = ℓ ((FRep.piBox X).ρ g w)} : Set A) := by
  refine dense.mono (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨f,hf,rfl⟩
  change ∀ i, f i ∈ trig G at hf
  rw [trig_eq_span] at hf
  refine multi_mem_of_mem_span M ?_ f hf
  intro a ha
  apply Submodule.subset_span
  choose x j k eq using ha
  let X i := (x i).rep
  let w i : X i := EuclideanSpace.single (k i) 1
  let ℓ i : Dual ℂ (X i) := EuclideanSpace.projₗ (j i)
  refine ⟨X, fun i ↦ (x i).simple, fun i ↦ (x i).urep.isContinuous_rep,
    tprod ℂ w, dualDistrib (tprod ℂ ℓ), fun g ↦ ?_⟩
  erw [M_apply, FRep.ρ_piBox, map_tprod, dualDistrib_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eq i]
  exact ((x i).urep.act_single ..).symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
