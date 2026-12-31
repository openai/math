module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Topology

/-!
# Density and singletons
-/

@[expose] public section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} [∀ i, Monoid (R i)]
variable {S : ι → Type*} [Π i, SetLike (S i) (R i)] [∀ i, SubmonoidClass (S i) (R i)]
variable {B : Π i, S i}

local notation "P" => Πʳ i, [R i, B i]

section Cut

open Classical

/-- Keep the coordinates in `s`, replacing the others by one. -/
@[to_additive /-- Keep the coordinates in `s`, replacing the others by zero. -/]
noncomputable def mulCut (s : Set ι) (x : P) : P where
  val := fun i => if i ∈ s then x i else 1
  property := x.eventually.mono (fun i hi => by
    change (if i ∈ s then x i else 1) ∈ B i
    split
    · exact hi
    · exact one_mem _)

@[to_additive]
theorem mulCut_apply (s : Set ι) (x : P) (i : ι) :
    mulCut s x i = if i ∈ s then x i else 1 := rfl

@[to_additive (attr := simp)]
theorem mulCut_apply_of_mem {s : Set ι} (x : P) {i : ι} (h : i ∈ s) :
    mulCut s x i = x i := by simp [mulCut_apply, h]

@[to_additive (attr := simp)]
theorem mulCut_apply_of_notMem {s : Set ι} (x : P) {i : ι} (h : i ∉ s) :
    mulCut s x i = 1 := by simp [mulCut_apply, h]

@[to_additive (attr := simp)]
theorem mulCut_empty (x : P) : mulCut ∅ x = 1 := by ext; simp

@[to_additive (attr := simp)]
theorem mulCut_univ (x : P) : mulCut univ x = x := by ext; simp

@[to_additive]
theorem mulCut_insert [DecidableEq ι] {s : Set ι} {i : ι} (hi : i ∉ s) (x : P) :
    mulCut (insert i s) x = mulSingle B i (x i) * mulCut s x := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [hi]
  · simp [mulCut_apply, h]

end Cut

variable [∀ i, TopologicalSpace (R i)]

@[to_additive]
theorem tendsto_mulCut (x : P) :
    Tendsto (fun s : Finset ι => mulCut (s : Set ι) x) atTop (𝓝 x) := by
  classical
  refine tendsto (fun i => tendsto_const_nhds.congr' ?_) ?_
  · filter_upwards [eventually_ge_atTop {i}] with s hs
    exact (mulCut_apply_of_mem x (Finset.singleton_subset_iff.mp hs)).symm
  · filter_upwards [tendsto_snd.eventually x.eventually] with ⟨s, i⟩ hi
    rw [mulCut_apply]
    split
    · exact hi
    · exact one_mem (B i)

variable [DecidableEq ι]

/-- To check a closed multiplicative property, it's enough to check singletons. -/
@[to_additive
/-- To check a closed additive property, it's enough to check singletons. -/]
theorem mul_induction {p : P → Prop} (x : P) (h1 : p 1)
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hsingle : ∀ i v, p (mulSingle B i v)) (hc : IsClosed {x | p x}) : p x := by
  apply hc.mem_of_tendsto (tendsto_mulCut x)
  apply Eventually.of_forall
  intro s
  change p (mulCut (s : Set ι) x)
  induction s using Finset.induction with
  | empty => simpa using h1
  | @insert i s hi ih =>
    rw [Finset.coe_insert, mulCut_insert hi]
    exact hmul _ _ (hsingle ..) ih

variable (B)

@[to_additive (attr := fun_prop)]
theorem continuous_mulSingle (i : ι) : Continuous (mulSingle B i) := by
  refine continuous_iff_continuousAt.mpr (fun a => ?_)
  refine tendsto (fun j => ?_) ?_
  · rcases eq_or_ne j i with rfl | h
    · simp_rw [mulSingle_eq_same]; exact tendsto_id
    · simp_rw [mulSingle_eq_of_ne _ _ h]; exact tendsto_const_nhds
  · filter_upwards [tendsto_snd.eventually (eventually_cofinite_ne i)] with ⟨x,j⟩ h
    rw [mulSingle_eq_of_ne _ _ h]
    exact one_mem (B j)

@[to_additive]
theorem isClosedEmbedding_mulSingle [∀ i, T2Space (R i)] (i : ι) :
    IsClosedEmbedding (mulSingle B i) :=
  Function.LeftInverse.isClosedEmbedding (f := fun x : P => x i)
    (mulSingle_eq_same B i) (continuous_eval i) (continuous_mulSingle B i)

end OAI.NumberTheory.Langlands.RestrictedProduct
