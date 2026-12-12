module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Groups.Group.Image

/-!
# Joint group of two systems

We work with the closure in the product. Its block image is the group
of the sum; the two projections are surjective. This follows immediately
from closed-image theory.

* Regularity of basic GL homomorphisms
* `RSys.joint` and group formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups
open Matrix

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

theorem regular_units_hom {X Y : Type} [Group X] [Monoid Y] [Preaffine X] [Preaffine Y]
    [RegularInv X] (f : X →* Yˣ) (h : Regular (fun x => (f x).val)) : Regular f := by
  refine regular_units_iff.mpr ⟨h, ?_⟩
  simp_rw [← map_inv]
  exact h.comp regular_inv

theorem regular_glSum : Regular (glSum (m := m) (n := n) (R := ℂ)) := by
  apply regular_units_hom
  apply regular_matrix
  rintro (i|i) (j|j)
  · exact regular_fst.units_val.matrix_apply i j
  · exact regular_const
  · exact regular_const
  · exact regular_snd.units_val.matrix_apply i j

theorem regular_glTens : Regular (glTens (m := m) (n := n) (R := ℂ)) := by
  apply regular_units_hom
  apply regular_matrix
  intro i j
  exact (regular_fst.units_val.matrix_apply i.1 j.1).mul
    (regular_snd.units_val.matrix_apply i.2 j.2)

theorem regular_glDual : Regular (glDual (n := n) (R := ℂ)) := by
  apply regular_units_hom
  exact regular_matrix fun i j => regular_inv.units_val.matrix_apply j i

theorem regular_glReindex (e : m ≃ n) : Regular (glReindex (R := ℂ) e) :=
  regular_units_hom (glReindex e).toMonoidHom
    (regular_matrix fun i j => regular_units_val.matrix_apply (e.symm i) (e.symm j))

theorem TensorExpr.regular_eval (e : TensorExpr) : Regular (e.eval (n := n) (R := ℂ)) := by
  induction e with
  | x => exact regular_id
  | one => exact regular_const
  | plus _ _ i j => exact regular_glSum.comp (i.prodMk j)
  | tens _ _ i j => exact regular_glTens.comp (i.prodMk j)
  | dual _ i => exact regular_glDual.comp i

section

variable (K : Type) [Field K] [Algebra K ℂ]

lemma equivariant_glSum : EquivariantOver K (glSum (m := m) (n := n) (R := ℂ)) :=
  fun _ _ a => twist_glSum _ a.1 a.2

lemma equivariant_glTens : EquivariantOver K (glTens (m := m) (n := n) (R := ℂ)) :=
  fun _ _ a => twist_glTens _ a.1 a.2

lemma equivariant_glDual : EquivariantOver K (glDual (n := n) (R := ℂ)) :=
  fun _ _ a => twist_glDual _ a

lemma equivariant_glReindex (e : m ≃ n) : EquivariantOver K (glReindex (R := ℂ) e) :=
  fun _ _ a => twist_glReindex _ _ a

lemma TensorExpr.equivariant_eval (e : TensorExpr) :
    EquivariantOver K (e.eval (n := n) (R := ℂ)) :=
  fun _ _ a => e.twist_eval _ a

end

theorem map_zSubgroupClosureOver_range
    {K : Type} [Field K] [Algebra K ℂ]
    {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
    [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
    [HasSigma X] [HasSigma Y]
    {f : X →* Y} (hf : Regular f) (he : EquivariantOver K f)
    {ι : Sort*} {s : ι → X} {t : ι → Y} (hst : ∀ i, t i = f (s i)) :
    (zSubgroupClosureOver K (Set.range s)).map f =
      zSubgroupClosureOver K (Set.range t) := by
  rw [hf.map_zSubgroupClosureOver he, ← Set.range_comp, show t = f ∘ s from funext hst]

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I m) (Y : RSys K I n)

/-- Joint group, in the product GL(m) × GL(n). -/
def joint : Subgroup (GL m ℂ × GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range fun i => (X.gen i, Y.gen i))

lemma gen_mem_joint (i) : (X.gen i, Y.gen i) ∈ X.joint Y :=
  subset_zSubgroupClosureOver _ _ ⟨i,rfl⟩

lemma T_mem_joint (i) : (X.T i, Y.T i) ∈ X.joint Y := X.gen_mem_joint Y (.inl i)

lemma jump_mem_joint {σ : GalC} (h : Fixes σ K) :
    (X.jump σ, Y.jump σ) ∈ X.joint Y :=
  X.gen_mem_joint Y (.inr ⟨σ,h⟩)

lemma zClosed_joint : ZClosed (SetLike.coe (X.joint Y)) := zClosed_zSubgroupClosureOver ..

lemma definedOver_joint : DefinedOver ℚ (SetLike.coe (X.joint Y)) :=
  definedOver_zSubgroupClosureOver ℚ _

lemma joint_minimal {G : Subgroup (GL m ℂ × GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (h : ∀ i, (X.gen i, Y.gen i) ∈ G) : X.joint Y ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ

lemma joint_map_fst :
    (X.joint Y).map (MonoidHom.fst _ _) = X.group :=
  map_zSubgroupClosureOver_range regular_monoidHom_fst (fun _ _ _ => rfl) (fun _ => rfl)

lemma joint_map_snd :
    (X.joint Y).map (MonoidHom.snd _ _) = Y.group :=
  map_zSubgroupClosureOver_range regular_monoidHom_snd (fun _ _ _ => rfl) (fun _ => rfl)

lemma joint_map_glSum :
    (X.joint Y).map glSum = (X.sum Y).group :=
  map_zSubgroupClosureOver_range regular_glSum (equivariant_glSum _) (X.sum_gen Y)

lemma joint_map_glTens :
    (X.joint Y).map glTens = (X.tens Y).group :=
  map_zSubgroupClosureOver_range regular_glTens (equivariant_glTens _) (X.tens_gen Y)

lemma mem_group_iff_joint_left {g} : g ∈ X.group ↔ ∃ h, (g,h) ∈ X.joint Y := by
  conv_lhs => rw [← X.joint_map_fst Y]
  simp

lemma mem_group_iff_joint_right {h} : h ∈ Y.group ↔ ∃ g, (g,h) ∈ X.joint Y := by
  conv_lhs => rw [← X.joint_map_snd Y]
  simp

lemma joint_le : X.joint Y ≤ X.group.prod Y.group := by
  rintro ⟨_,_⟩ h
  exact ⟨(X.mem_group_iff_joint_left Y).mpr ⟨_,h⟩, (X.mem_group_iff_joint_right Y).mpr ⟨_,h⟩⟩

lemma mem_joint {p : GL m ℂ × GL n ℂ} :
    p ∈ X.joint Y ↔ glSum p ∈ (X.sum Y).group := by
  rw [← joint_map_glSum, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self_of_injective
    glSum_injective]

lemma mem_group_sum {x} :
    x ∈ (X.sum Y).group ↔ ∃ p ∈ X.joint Y, glSum p = x := by
  rw [← joint_map_glSum]
  rfl

lemma group_sum_le :
    (X.sum Y).group ≤ (X.group.prod Y.group).map glSum := by
  rw [← joint_map_glSum]
  exact Subgroup.map_mono (X.joint_le Y)

lemma joint_map_swap :
    (X.joint Y).map MulEquiv.prodComm.toMonoidHom = Y.joint X :=
  map_zSubgroupClosureOver_range (regular_snd.prodMk regular_fst)
    (fun _ _ _ => rfl) (fun _ => rfl)

lemma mem_joint_swap (p : GL m ℂ × GL n ℂ) (h : p ∈ X.joint Y) :
    p.swap ∈ Y.joint X := by
  rw [← X.joint_map_swap Y]
  exact ⟨_,h,rfl⟩

lemma group_dual :
    X.dual.group = X.group.map glDual :=
  (map_zSubgroupClosureOver_range regular_glDual (equivariant_glDual _) X.dual_gen).symm

lemma group_reindex (e : m ≃ n) :
    (X.reindex e).group = X.group.map (glReindex e).toMonoidHom :=
  (map_zSubgroupClosureOver_range (f := (glReindex e).toMonoidHom)
    (regular_glReindex e) (equivariant_glReindex _ e) (X.reindex_gen e)).symm

lemma group_eval (e : TensorExpr) :
    (X.eval e).group = X.group.map e.eval :=
  (map_zSubgroupClosureOver_range e.regular_eval (e.equivariant_eval _) (X.eval_gen e)).symm

variable (K I)

lemma group_trivialSys :
    (trivialSys K I m).group = ⊥ :=
  bot_unique ((trivialSys K I m).group_minimal zClosed_subgroup_bot
    definedOver_subgroup_bot (by simp))

lemma group_unit : (unit K I).group = ⊥ :=
  group_trivialSys K I

end RSys

/-! ## Twisting by a line -/

lemma regular_gl1 : Regular (gl1 (R := ℂ)) :=
  regular_units_hom (X := GL Unit ℂ) (Y := ℂ) (gl1 (R := ℂ)).toMonoidHom
    (regular_units_val.matrix_apply () ())

lemma regular_gl1_symm : Regular (gl1 (R := ℂ)).symm :=
  regular_units_hom (X := ℂˣ) (Y := Matrix Unit Unit ℂ) (gl1 (R := ℂ)).symm.toMonoidHom
    (regular_matrix fun _ _ => regular_units_val)

section

variable {R : Type*} [CommRing R]

/-- Action for line twist. -/
def glLineTwist : GL m R × GL Unit R →* GL m R where
  toFun p := gl1 p.2 • p.1
  map_one' := by simp
  map_mul' p q := by simp [gl_smul_mul_smul]

lemma glLineTwist_apply (p : GL m R × GL Unit R) :
    glLineTwist p = gl1 p.2 • p.1 := rfl

lemma glLineTwist_eq :
    glLineTwist (m := m) (R := R) =
      (glReindex (Equiv.prodPUnit m)).toMonoidHom.comp glTens :=
  MonoidHom.ext (fun _ => gl1_smul_eq_reindex ..)

end

lemma regular_glLineTwist : Regular (glLineTwist (m := m) (R := ℂ)) := by
  rw [glLineTwist_eq]
  exact (regular_glReindex _).comp regular_glTens

lemma Regular.smul_gl {X : Type} [Preaffine X]
    {f : X → ℂˣ} {g : X → GL m ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x • g x) := by
  simpa [Function.comp_def, glLineTwist_apply] using
    regular_glLineTwist.comp (hg.prodMk (regular_gl1_symm.comp hf))

lemma RSys.joint_map_glLineTwist {K : IntermediateField ℚ ℂ} {I : Type*}
    (X : RSys K I m) (t : RSys K I Unit) :
    (X.joint t).map glLineTwist = (X.lineTwist t).group := by
  rw [X.lineTwist_eq_tens, group_reindex, glLineTwist_eq, ← Subgroup.map_map, joint_map_glTens]

lemma det_glSum {R : Type*} [CommRing R] (p : GL m R × GL n R) :
    (glSum p).det = p.1.det * p.2.det :=
  Units.ext (det_fromBlocks_zero₂₁ ..)

end OAI.NumberTheory.Transcendence.Groups
