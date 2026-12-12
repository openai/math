module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Extraction certificate for two systems

To witness that `Y` captures `X` (at the group level), an easy test
is to express the first action of their joint group in terms of
the second via a tensor expression and rational matrices.

* `JointExtract`: the test.
* `GeneratedBy.exists_jointExtract`: existence.

The latter follows by extending the sandwich lemma for natural operators
to the joint group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  (X : RSys K I m) (Y : RSys K I n)

def JointExtract (e : TensorExpr)
    (A : Matrix m (e.idx n) ℚ) (B : Matrix (e.idx n) m ℚ) : Prop :=
  ∀ g h, (g,h) ∈ X.joint Y →
    g.val = A.map (algebraMap ℚ ℂ) * (e.eval h).val * B.map (algebraMap ℚ ℂ)

theorem joint_map_eval (e f : TensorExpr) :
    (X.joint Y).map (MonoidHom.prodMap e.eval f.eval) =
      (X.eval e).joint (Y.eval f) :=
  map_zSubgroupClosureOver_range
    ((e.regular_eval.comp regular_fst).prodMk (f.regular_eval.comp regular_snd))
    (fun _ _ p => Prod.ext (e.twist_eval _ p.1) (f.twist_eval _ p.2))
    (fun _ => Prod.ext (X.eval_gen ..) (Y.eval_gen ..))

theorem eval_mem_joint (e f : TensorExpr) {g h} (hp : (g,h) ∈ X.joint Y) :
    (e.eval g, f.eval h) ∈ (X.eval e).joint (Y.eval f) := by
  rw [← joint_map_eval]
  exact ⟨_, hp, rfl⟩

private abbrev GOp (K : IntermediateField ℚ ℂ) (I : Type*) :=
  ∀ {l : Type} [DecidableEq l] [Fintype l], RSys K I l → GL l ℂ

private def natPairs : Subgroup (GL m ℂ × GL n ℂ) where
  carrier := {p | ∃ A : GOp K I, Op.Natural (fun Z => (A Z).val) ∧ p = (A X, A Y)}
  one_mem' := ⟨fun _ => 1, .one, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨fun Z => A Z * B Z, hA.mul hB, rfl⟩
  inv_mem' := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨fun Z => (A Z)⁻¹, .inv A hA, rfl⟩

private lemma defined_natPairs : DefinedOver ℚ (SetLike.coe (natPairs X Y)) := by
  rintro σ hσ _ ⟨A,hA,rfl⟩
  refine ⟨fun Z => twist σ (A Z), ⟨fun {_ _ _ _ _ _ X Y f} hf => ?_⟩, rfl⟩
  have h := congrArg (twist σ) (hA.comm hf)
  rw [twist_matrix_mul, twist_matrix_mul, hf.rat _ hσ] at h
  exact h

private lemma joint_subset_natPairs :
    SetLike.coe (X.joint Y) ⊆ zClosure (SetLike.coe (natPairs X Y)) := by
  rw [← coe_zSubgroupClosure]
  apply X.joint_minimal Y (zClosed_zSubgroupClosure _)
  · rw [coe_zSubgroupClosure]
    exact (defined_natPairs X Y).zClosure
  intro i
  exact subset_zSubgroupClosure _
    ⟨fun Z => Z.gen i, ⟨fun h => h.gen_comm _⟩, rfl⟩

variable {X Y}

theorem Subquotient.exists_joint_sandwich (h : X.Subquotient Y) :
    ∃ (A : Matrix m n ℚ) (B : Matrix n m ℚ),
    ∀ g h, (g,h) ∈ X.joint Y →
      g.val = A.map (algebraMap ℚ ℂ) * h.val * B.map (algebraMap ℚ ℂ) := by
  obtain ⟨A,B,hab⟩ := h.exists_sandwich
  refine ⟨A,B, fun g h hp =>
    Regular.eqOn_zClosure
      (g := fun p => A.map (algebraMap ℚ ℂ) * p.2.val * B.map (algebraMap ℚ ℂ))
      regular_fst.units_val
      ((regular_const.matrix_mul regular_snd.units_val).matrix_mul regular_const)
      ?_ (joint_subset_natPairs _ _ hp)⟩
  rintro _ ⟨_,hn,rfl⟩
  exact hab hn

theorem GeneratedBy.exists_jointExtract (h : X.GeneratedBy Y) :
    ∃ e A B, X.JointExtract Y e A B := by
  obtain ⟨e,he⟩ := h
  obtain ⟨A,B,hab⟩ := he.exists_joint_sandwich
  exact ⟨e,A,B, fun _ _ hp => hab _ _ (eval_mem_joint _ _ .x _ hp)⟩

theorem IsHom.joint_comm {L : Matrix n m ℂ} (h : X.IsHom Y L)
    {g a} (hp : (g,a) ∈ X.joint Y) :
    L * g.val = a.val * L := by
  refine Regular.eqOn_zClosure (f := fun p : GL m ℂ × GL n ℂ => L * p.1.val) (g := fun p => p.2.val * L)
    (regular_const.matrix_mul regular_fst.units_val)
    (regular_snd.units_val.matrix_mul regular_const)
    ?_ (joint_subset_natPairs _ _ hp)
  rintro _ ⟨_,hn,rfl⟩
  exact hn.comm h

end OAI.NumberTheory.Transcendence.Groups.RSys
