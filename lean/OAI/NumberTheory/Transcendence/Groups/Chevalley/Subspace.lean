module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Units
public import OAI.NumberTheory.Transcendence.Groups.Moment
public import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic

/-!
# Chevalley: subspace stabilizer

First step towards the line stabilizer: the group is the stabilizer of a
subspace in a positive tensor construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Expressions not involving duals. -/
inductive TensorExpr.Positive : TensorExpr → Prop where
  | x : Positive .x
  | one : Positive .one
  | plus {e f} : Positive e → Positive f → Positive (e.plus f)
  | tens {e f} : Positive e → Positive f → Positive (e.tens f)

variable {n : Type} [DecidableEq n] [Fintype n]

namespace Moment

/-- A matrix function is read on GL by a moment. -/
def Reads (μ : Moment n) (f : Matrix n n ℂ → ℂ) : Prop :=
  ∃ v, ∀ g : GL n ℂ, f g.val = v ⬝ᵥ μ.value g

variable {μ ν : Moment n} {f h : Matrix n n ℂ → ℂ}


lemma reads_zero (μ : Moment n) : μ.Reads 0 :=
  ⟨0, fun _ => (zero_dotProduct _).symm⟩

lemma Reads.add (hf : μ.Reads f) (hh : ν.Reads h) :
    (μ.plus ν).Reads (f + h) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hh
  refine ⟨Sum.elim v w, fun g => ?_⟩
  rw [Pi.add_apply, hv, hw, value_plus]
  change _ = Sum.elim v w ⬝ᵥ Sum.elim (μ.value g) (ν.value g)
  simp [dotProduct, Fintype.sum_sum_type]

lemma Reads.plus_left (hf : μ.Reads f) (ν : Moment n) :
    (μ.plus ν).Reads f := by simpa using hf.add ν.reads_zero

lemma Reads.plus_right (hf : ν.Reads f) (μ : Moment n) :
    (μ.plus ν).Reads f := by simpa using μ.reads_zero.add hf

lemma Reads.mul (hf : μ.Reads f) (hh : ν.Reads h) :
    (μ.tens ν).Reads (f * h) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hh
  refine ⟨vecTensor v w, fun g => ?_⟩
  rw [Pi.mul_apply, hv, hw, value_tens]
  exact (dotProduct_vecTensor_vecTensor ..).symm

lemma reads_const (c : ℂ) : (one (n := n)).Reads (fun _ => c) := by
  refine ⟨Pi.single () c, fun g => ?_⟩
  erw [single_dotProduct, value_one_moment, mul_one]

lemma reads_entry (i j : n) : (col j).Reads (fun A => A i j) := by
  refine ⟨Pi.single i 1, fun g => ?_⟩
  erw [single_dotProduct, value_col, one_mul]
  rfl

/-- Every polynomial in matrix entries is read by a positive moment. -/
lemma exists_positive_reads (hf : Regular f) :
    ∃ μ : Moment n, μ.e.Positive ∧ (∀ g : GL n ℂ, μ.Works g) ∧ μ.Reads f := by
  let S : Subalgebra ℂ (Matrix n n ℂ → ℂ) :=
    { carrier := {h | ∃ μ : Moment n, μ.e.Positive ∧ (∀ g : GL n ℂ, μ.Works g) ∧ μ.Reads h}
      add_mem' := by
        rintro _ _ ⟨μ, a, b, c⟩ ⟨ν, d, e, f⟩
        exact ⟨μ.plus ν, a.plus d, fun g => (b g).plus (e g), c.add f⟩
      mul_mem' := by
        rintro _ _ ⟨μ, a, b, c⟩ ⟨ν, d, e, f⟩
        exact ⟨μ.tens ν, a.tens d, fun g => (b g).tens (e g), c.mul f⟩
      algebraMap_mem' := fun c => ⟨one, .one, works_one, reads_const c⟩ }
  have le : coords (Matrix n n ℂ) ≤ S := by
    refine iSup_le fun i => Subalgebra.map_le.mpr ?_
    rw [coords_pi_complex]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨col j, .x, fun g => works_col g j, reads_entry i j⟩
  exact le hf.mem_coords

/-- Simultaneous reading. -/
lemma exists_positive_reads_finset (s : Finset (coords (Matrix n n ℂ))) :
    ∃ μ : Moment n, μ.e.Positive ∧ (∀ g : GL n ℂ, μ.Works g) ∧ ∀ f ∈ s, μ.Reads f.val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one, .one, works_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨μ, hp, hw, hr⟩ := exists_positive_reads (regular_coord a)
    obtain ⟨ν, hq, hx, hs⟩ := ih
    refine ⟨μ.plus ν, hp.plus hq, fun g => (hw g).plus (hx g), fun f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact hr.plus_left _
    · exact (hs f hf).plus_right _

end Moment

/-- Algebraic subgroup as stabilizer of a subspace, over its field of definition. -/
theorem chevalley_subspace (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ))
    (hz : ZClosed (SetLike.coe G)) (hd : DefinedOver K (SetLike.coe G)) :
    ∃ (e : TensorExpr) (S : Submodule ℂ (e.idx n → ℂ)),
      e.Positive ∧ DefinedOver K (SetLike.coe S) ∧
      ∀ g, g ∈ G ↔ MatStable (e.eval g).val S := by
  obtain ⟨s, hs⟩ := (zClosed_zClosure (s := Units.val '' SetLike.coe G)).finite_equations
  have eqn (g : GL n ℂ) : g ∈ G ↔ ∀ f ∈ s, f.val g.val = 0 := by
    change g ∈ SetLike.coe G ↔ _
    rw [← hz.zClosure_eq, principalChart_GL.zClosure_eq, hs]
    rfl
  obtain ⟨μ, hp, hw, hr⟩ := Moment.exists_positive_reads_finset s
  let H := G.map μ.e.eval
  have hdH : DefinedOver K (SetLike.coe H) :=
    hd.image (fun σ _ => μ.e.twist_eval σ)
  have hd1 : DefinedOver K {μ.value (1 : GL n ℂ)} := by
    rw [definedOver_singleton_iff, μ.value_one]
    exact fun σ _ => funext fun _ => map_intCast σ _
  refine ⟨μ.e, glOrbitSpan H {μ.value 1}, hp, hdH.glOrbitSpan hd1, fun g =>
    ⟨fun hg => matStable_glOrbitSpan H _ ⟨_, hg, rfl⟩, fun h => (eqn g).mpr ?_⟩⟩
  intro f hf
  obtain ⟨v, hv⟩ := hr f hf
  have work (x : GL n ℂ) : (μ.e.eval x).val *ᵥ μ.value 1 = μ.value x := hw x
  rw [hv, ← work]
  refine eq_of_mem_glOrbitSpan H _ (h (mem_glOrbitSpan _ _ rfl))
    (f := dotProductEquiv ℂ μ.idx v) (g := 0) ?_
  rintro _ ⟨x, hx, rfl⟩ _ rfl
  rw [work]
  exact (hv x).symm.trans ((eqn x).mp hx f hf)

end OAI.NumberTheory.Transcendence.Groups
