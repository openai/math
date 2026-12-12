module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup
public import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup

/-!
# Canonical projection of groups

For `h : X.GeneratedBy Y`, we construct a regular surjective homomorphism
`h.proj : Y.group →* X.group` defined over ℚ and compatible with all generators.
Such a homomorphism is unique. Its graph is exactly the joint group.

The construction uses functionality of the joint group: by the extraction lemma,
the X-component must be a rational linear projection of a tensor construction
on the Y-component.

Compatibility with all the tensor constructions, morphisms and subobjects follows
from compatibility with generators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open Function (Surjective Bijective)

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)

/-! ## Extension principles -/

section
variable {G : Type} [Preaffine G] [Group G] [ZFiniteType G] [ZSeparated G]
variable [RegularMul G] [RegularInv G] [HasSigma G]

lemma range_eq_zSubgroupClosureOver {f : X.group →* G}
    (hf : Regular f) (hr : RationalOn ℚ f) {t : Gen K I → G}
    (he : ∀ i, f (X.genElt i) = t i) :
    f.range = zSubgroupClosureOver ℚ (Set.range t) := by
  rw [show t = f ∘ X.genElt from funext fun i => (he i).symm, Set.range_comp,
    ← hf.map_zSubgroupClosureOver_on hr X.zClosed_group X.definedOver_group,
    ← Set.range_comp]
  change f.range = (X.group.subgroupOf X.group).map f
  rw [Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map]

lemma hom_ext_gen {f g : X.group →* G}
    (hf : Regular f) (hr : RationalOn ℚ f) (hg : Regular g) (hs : RationalOn ℚ g)
    (he : ∀ i, f (X.genElt i) = g (X.genElt i)) :
    f = g := by
  have e : (f.prod g).range = (f.prod f).range := by
    rw [X.range_eq_zSubgroupClosureOver (hf.monoidHom_prod hf)
      (rationalOn_prod_iff.mpr ⟨hr, hr⟩) (fun _ => rfl)]
    exact X.range_eq_zSubgroupClosureOver (hf.monoidHom_prod hg)
      (rationalOn_prod_iff.mpr ⟨hr, hs⟩) (fun i => Prod.ext rfl (he i).symm)
  refine MonoidHom.ext fun x => ?_
  obtain ⟨_, h⟩ := e.le ⟨x, rfl⟩
  exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)

end

lemma mem_joint_comm {x y} :
    (x, y) ∈ X.joint Y ↔ (y, x) ∈ Y.joint X :=
  ⟨X.mem_joint_swap Y _, Y.mem_joint_swap X _⟩

/-! ## Construction and characterization -/

variable {X Y Z W}

namespace GeneratedBy

section

variable (h : X.GeneratedBy Y)
include h

lemma joint_unique {x x' y} (hxy : (x, y) ∈ X.joint Y) (hxy' : (x', y) ∈ X.joint Y) :
    x = x' := by
  obtain ⟨_, _, _, e⟩ := h.exists_jointExtract
  exact Units.ext ((e _ _ hxy).trans (e _ _ hxy').symm)

lemma exists_projection :
    ∃ f : Y.group →* X.group, ∀ g : Y.group, ((f g).val, g.val) ∈ X.joint Y := by
  have hf (g : Y.group) : ∃ x : X.group, (x.val, g.val) ∈ X.joint Y := by
    obtain ⟨x, hx⟩ := (X.mem_group_iff_joint_right Y).mp g.prop
    exact ⟨⟨x, (X.joint_le Y hx).1⟩, hx⟩
  choose f hf using hf
  exact ⟨{
    toFun := f
    map_one' := Subtype.ext (h.joint_unique (hf 1) (X.joint Y).one_mem)
    map_mul' a b := Subtype.ext (h.joint_unique (hf (a * b)) ((X.joint Y).mul_mem (hf a) (hf b)))
  }, hf⟩

/-- Canonical projection of groups for `h : X.GeneratedBy Y`. -/
def proj : Y.group →* X.group := h.exists_projection.choose

lemma proj_mem_joint (g : Y.group) : ((h.proj g).val, g.val) ∈ X.joint Y :=
  h.exists_projection.choose_spec g

lemma proj_eq_iff {g : Y.group} {x} :
    (h.proj g).val = x ↔ (x, g.val) ∈ X.joint Y :=
  ⟨fun e => e ▸ h.proj_mem_joint g, h.joint_unique (h.proj_mem_joint g)⟩

lemma surjective_proj : Surjective h.proj := by
  intro x
  obtain ⟨g, hg⟩ := (X.mem_group_iff_joint_left Y).mp x.prop
  exact ⟨⟨g, (X.joint_le Y hg).2⟩, Subtype.ext (h.proj_eq_iff.mpr hg)⟩

@[simp]
lemma proj_genElt (i : Gen K I) : h.proj (Y.genElt i) = X.genElt i :=
  Subtype.ext (h.proj_eq_iff.mpr (X.gen_mem_joint Y i))

lemma proj_T (i : I) :
    h.proj ⟨Y.T i, Y.T_mem_group i⟩ = ⟨X.T i, X.T_mem_group i⟩ :=
  h.proj_genElt (.inl i)

lemma proj_jump {σ : GalC} (hσ : Fixes σ K) :
    h.proj ⟨Y.jump σ, Y.jump_mem_group hσ⟩ = ⟨X.jump σ, X.jump_mem_group hσ⟩ :=
  h.proj_genElt (.inr ⟨σ, hσ⟩)

/-- Projection viewed as a representation. -/
def rep : Y.group →* GL n ℂ := X.group.subtype.comp h.proj

@[simp]
lemma rep_apply (g : Y.group) : h.rep g = (h.proj g).val := rfl

lemma regular_rep : Regular h.rep := by
  obtain ⟨e, A, B, he⟩ := h.exists_jointExtract
  exact regular_units_hom _ (((regular_const.matrix_mul
    (e.regular_eval.comp regular_subtype_val).units_val).matrix_mul regular_const).congr
      (fun g => (he _ _ (h.proj_mem_joint g)).symm))

lemma regular_proj : Regular h.proj :=
  regular_subtype_iff.mpr h.regular_rep

lemma rationalOn_proj : RationalOn ℚ (fun g => (h.proj g).val) := by
  intro σ hσ g hg hg'
  exact (h.proj_eq_iff.mpr (X.definedOver_joint Y σ hσ (h.proj_mem_joint ⟨g, hg⟩))).symm

lemma rationalOn_rep : RationalOn ℚ h.rep :=
  h.rationalOn_proj

lemma rep_eq {f : Y.group →* GL n ℂ}
    (hf : Regular f) (hr : RationalOn ℚ f)
    (he : ∀ i, f (Y.genElt i) = X.gen i) :
    h.rep = f :=
  Y.hom_ext_gen h.regular_rep h.rationalOn_rep hf hr (fun i => by simp [he])

lemma proj_val_eq {f : Y.group →* GL n ℂ}
    (hf : Regular f) (hr : RationalOn ℚ f)
    (he : ∀ i, f (Y.genElt i) = X.gen i) (g : Y.group) :
    (h.proj g).val = f g :=
  DFunLike.congr_fun (h.rep_eq hf hr he) g

lemma proj_eq {f : Y.group →* X.group}
    (hf : Regular f) (hr : RationalOn ℚ (fun g => (f g).val))
    (he : ∀ i, f (Y.genElt i) = X.genElt i) :
    h.proj = f :=
  MonoidHom.ext fun g => Subtype.ext (h.proj_val_eq (f := X.group.subtype.comp f)
    (regular_subtype_iff.mp hf) hr (fun i => congrArg Subtype.val (he i)) g)

end

@[simp]
lemma proj_refl (hx : X.GeneratedBy X) : hx.proj = MonoidHom.id _ :=
  hx.proj_eq regular_id rationalOn_val (fun _ => rfl)

lemma proj_trans (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) :
    (h.trans h').proj = h.proj.comp h'.proj :=
  (h.trans h').proj_eq (h.regular_proj.comp h'.regular_proj)
    (h.rationalOn_proj.comp h'.rationalOn_proj) (by simp)

lemma proj_proj (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) (g : Z.group) :
    h.proj (h'.proj g) = (h.trans h').proj g := by
  rw [h.proj_trans h']
  rfl

lemma leftInverse_proj (h : X.GeneratedBy Y) (h' : Y.GeneratedBy X) :
    Function.LeftInverse h.proj h'.proj :=
  fun _ => by rw [h.proj_proj, proj_refl]; rfl

lemma bijective_proj (h : X.GeneratedBy Y) (h' : Y.GeneratedBy X) :
    Bijective h.proj :=
  ⟨(h'.leftInverse_proj h).injective, h.surjective_proj⟩

/-! ## Common source -/

section

variable (hx : X.GeneratedBy Z) (hy : Y.GeneratedBy Z)
include hx hy

lemma range_rep_prod :
    (hx.rep.prod hy.rep).range = X.joint Y :=
  Z.range_eq_zSubgroupClosureOver (hx.regular_rep.monoidHom_prod hy.regular_rep)
    (rationalOn_prod_iff.mpr ⟨hx.rationalOn_rep, hy.rationalOn_rep⟩)
    (by simp)

lemma mem_joint_iff {x y} :
    (x, y) ∈ X.joint Y ↔ ∃ g : Z.group, (hx.proj g).val = x ∧ (hy.proj g).val = y := by
  rw [← hx.range_rep_prod hy]
  simp

lemma projs_mem_joint (g : Z.group) :
    ((hx.proj g).val, (hy.proj g).val) ∈ X.joint Y :=
  (hx.mem_joint_iff hy).mpr ⟨g, rfl, rfl⟩

lemma isHom_iff {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ g : Z.group, f * (hx.proj g).val.val = (hy.proj g).val.val * f := by
  refine ⟨fun h => ⟨h.rat, fun g => h.joint_comm (hx.projs_mem_joint hy g)⟩, ?_⟩
  rintro ⟨hr, h⟩
  exact isHom_iff_gen.mpr ⟨hr, fun i => by simpa using h (Z.genElt i)⟩

end

lemma isSub_iff (h : X.GeneratedBy Y) {S : Submodule ℂ (n → ℂ)} :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ g : Y.group, MatStable (h.proj g).val.val S := by
  rw [isSub_iff_group]
  refine and_congr Iff.rfl ?_
  exact Subtype.forall.symm.trans (h.surjective_proj.forall (p := fun g => MatStable g.val.val S))

/-! ## Compatibility with tensor constructions -/

lemma proj_unary (hx : X.GeneratedBy Z) (hy : Y.GeneratedBy Z)
    {f : GL n ℂ →* GL m ℂ}
    (hf : Regular f) (hr : EquivariantOver ℚ f) (he : ∀ i, Y.gen i = f (X.gen i))
    (g : Z.group) :
    (hy.proj g).val = f (hx.proj g).val :=
  hy.proj_val_eq (hf.monoidHom_comp hx.regular_rep)
    (hr.comp_rationalOn hx.rationalOn_rep) (by simp [he]) g

lemma proj_binary (hx : X.GeneratedBy Z) (hy : Y.GeneratedBy Z) (hw : W.GeneratedBy Z)
    {f : GL n ℂ × GL m ℂ →* GL p ℂ}
    (hf : Regular f) (hr : EquivariantOver ℚ f)
    (he : ∀ i, W.gen i = f (X.gen i, Y.gen i)) (g : Z.group) :
    (hw.proj g).val = f ((hx.proj g).val, (hy.proj g).val) :=
  hw.proj_val_eq (hf.monoidHom_comp (hx.regular_rep.monoidHom_prod hy.regular_rep))
    (hr.comp_rationalOn (rationalOn_prod_iff.mpr ⟨hx.rationalOn_rep, hy.rationalOn_rep⟩))
    (by simp [he]) g

lemma proj_sum (hx : X.GeneratedBy Z) (hy : Y.GeneratedBy Z) (g : Z.group) :
    ((hx.sum hy).proj g).val = glSum ((hx.proj g).val, (hy.proj g).val) :=
  hx.proj_binary hy _ regular_glSum (equivariant_glSum _) (X.sum_gen Y) g

lemma proj_tens (hx : X.GeneratedBy Z) (hy : Y.GeneratedBy Z) (g : Z.group) :
    ((hx.tens hy).proj g).val = glTens ((hx.proj g).val, (hy.proj g).val) :=
  hx.proj_binary hy _ regular_glTens (equivariant_glTens _) (X.tens_gen Y) g

lemma proj_dual (h : X.GeneratedBy Y) (g : Y.group) :
    (h.dual.proj g).val = glDual (h.proj g).val :=
  h.proj_unary _ regular_glDual (equivariant_glDual _) X.dual_gen g

lemma proj_eval (h : X.GeneratedBy Y) (e : TensorExpr) (g : Y.group) :
    ((h.eval e).proj g).val = e.eval (h.proj g).val :=
  h.proj_unary _ e.regular_eval (e.equivariant_eval _) (X.eval_gen e) g

lemma proj_reindex (h : X.GeneratedBy Y) (e : n ≃ l) (g : Y.group) :
    ((h.reindex e).proj g).val = glReindex e (h.proj g).val :=
  h.proj_unary _ (f := (glReindex e).toMonoidHom) (regular_glReindex e)
    (equivariant_glReindex _ e) (X.reindex_gen e) g

lemma proj_trivialSys (h : (trivialSys K I n).GeneratedBy Y) (g : Y.group) :
    h.proj g = 1 := by
  apply Subtype.ext
  generalize h.proj g = a
  exact Subgroup.mem_bot.mp ((group_trivialSys K I).le a.prop)

lemma proj_unit (h : (RSys.unit K I).GeneratedBy Y) (g : Y.group) :
    h.proj g = 1 := h.proj_trivialSys g

end GeneratedBy

lemma IsHom.proj_comm {f : Matrix m n ℂ} (hf : X.IsHom Y f)
    (hx : X.GeneratedBy Z) (hy : Y.GeneratedBy Z) (g : Z.group) :
    f * (hx.proj g).val.val = (hy.proj g).val.val * f :=
  ((hx.isHom_iff hy).mp hf).2 g

@[simp]
lemma proj_eval_self {e : TensorExpr} (h : (X.eval e).GeneratedBy X) (g : X.group) :
    (h.proj g).val = e.eval g.val := by
  rw [(GeneratedBy.refl X).proj_eval, GeneratedBy.proj_refl]
  rfl

variable (X Y)

/-- Decompose an element of the group of a sum into its projections. -/
lemma eq_glSum_proj (g : (X.sum Y).group) :
    g.val = glSum (((X.generatedBy_sum_left Y).proj g).val,
      ((X.generatedBy_sum_right Y).proj g).val) := by
  rw [← GeneratedBy.proj_sum, GeneratedBy.proj_refl]
  rfl

lemma eq_glSum_iff (g : (X.sum Y).group) {a b} :
    g.val = glSum (a, b) ↔
      ((X.generatedBy_sum_left Y).proj g).val = a ∧
      ((X.generatedBy_sum_right Y).proj g).val = b := by
  rw [X.eq_glSum_proj Y g, glSum_injective.eq_iff, Prod.mk.injEq]

lemma proj_glSum_left (p) (hp : glSum p ∈ (X.sum Y).group) :
    ((X.generatedBy_sum_left Y).proj ⟨glSum p, hp⟩).val = p.1 :=
  ((X.eq_glSum_iff Y ⟨glSum p, hp⟩).mp rfl).1

lemma proj_glSum_right (p) (hp : glSum p ∈ (X.sum Y).group) :
    ((X.generatedBy_sum_right Y).proj ⟨glSum p, hp⟩).val = p.2 :=
  ((X.eq_glSum_iff Y ⟨glSum p, hp⟩).mp rfl).2

/-! ## Transfer by inclusion of joint groups -/

variable {X Y}
variable {U : RSys L J n} {V : RSys L J m}

lemma joint_le_iff_sum :
    U.joint V ≤ X.joint Y ↔ (U.sum V).group ≤ (X.sum Y).group := by
  refine ⟨fun h => ?_, fun h _ hp => (X.mem_joint Y).mpr (h ((U.mem_joint V).mp hp))⟩
  rw [← joint_map_glSum, ← joint_map_glSum]
  exact Subgroup.map_mono h

lemma joint_le_swap (h : U.joint V ≤ X.joint Y) : V.joint U ≤ Y.joint X := by
  rw [← U.joint_map_swap, ← X.joint_map_swap]
  exact Subgroup.map_mono h

lemma group_left_le (h : U.joint V ≤ X.joint Y) : U.group ≤ X.group := by
  rw [← U.joint_map_fst V, ← X.joint_map_fst Y]
  exact Subgroup.map_mono h

lemma group_right_le (h : U.joint V ≤ X.joint Y) : V.group ≤ Y.group := by
  rw [← U.joint_map_snd V, ← X.joint_map_snd Y]
  exact Subgroup.map_mono h

lemma joint_eval_le (h : U.joint V ≤ X.joint Y) (e f : TensorExpr) :
    (U.eval e).joint (V.eval f) ≤ (X.eval e).joint (Y.eval f) := by
  rw [← joint_map_eval, ← joint_map_eval]
  exact Subgroup.map_mono h

lemma IsHom.of_joint_le {f : Matrix m n ℂ} (h : X.IsHom Y f)
    (hle : U.joint V ≤ X.joint Y) : U.IsHom V f :=
  isHom_iff_joint.mpr ⟨h.rat, fun _ _ hp => h.joint_comm (hle hp)⟩

lemma Subquotient.of_joint_le (h : X.Subquotient Y)
    (hle : U.joint V ≤ X.joint Y) : U.Subquotient V :=
  h.transfer (fun _ hS => hS.of_group_le (joint_le_iff_sum.mp (joint_le_swap hle)))

lemma GeneratedBy.of_joint_le (h : X.GeneratedBy Y)
    (hle : U.joint V ≤ X.joint Y) : U.GeneratedBy V := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, h.of_joint_le (joint_eval_le hle .x e)⟩

lemma GeneratedBy.proj_of_joint_le (h : X.GeneratedBy Y) (hle : U.joint V ≤ X.joint Y)
    (g : V.group) :
    ((h.of_joint_le hle).proj g).val =
      (h.proj ⟨g.val, group_right_le hle g.prop⟩).val :=
  (h.proj_eq_iff.mpr (hle ((h.of_joint_le hle).proj_mem_joint g))).symm

variable (X Y) in
lemma joint_restrict_le (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).joint (Y.restrict L r) ≤ X.joint Y :=
  joint_le_iff_sum.mpr ((X.sum Y).group_restrict_le hKL r)

lemma GeneratedBy.proj_restrict (h : X.GeneratedBy Y) (hKL : K ≤ L)
    (r : J → I) (g : (Y.restrict L r).group) :
    ((h.restrict hKL r).proj g).val =
      (h.proj ⟨g.val, Y.group_restrict_le hKL r g.prop⟩).val :=
  h.proj_of_joint_le (X.joint_restrict_le Y hKL r) g

end OAI.NumberTheory.Transcendence.Groups.RSys
