module

public import OAI.NumberTheory.Langlands.AG.QPCycle
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.QPPush
public import OAI.NumberTheory.Langlands.AG.EulerAt

/-!
# Accounting tools for calibration

Notation: `pull` is simply shorthand for evaluating flat pull
(with no validity claim if not Chow flat).
Kit assumptions group the common Chow theory inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

class Kit (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] :
    Prop where
  toChowModelAPI : ChowModelAPI k
  toChowPointAPI : ChowPointAPI k
  toFlatAPI : FlatAPI k
  toQPFlatAPI : QPFlatAPI k
  toFlatCyclesAPI : FlatCyclesAPI k
  toQPCycleAPI : QPCycleAPI k
  toQPPushAPI : QPPushAPI k
  toLocalDegreeAPI : LocalDegreeAPI k
  toTotalChowAPI : TotalChowAPI k
  toEulerOnAPI : EulerOnAPI k

attribute [scoped instance]
  Kit.toChowModelAPI Kit.toChowPointAPI Kit.toFlatAPI Kit.toQPFlatAPI
  Kit.toFlatCyclesAPI Kit.toQPCycleAPI Kit.toQPPushAPI Kit.toLocalDegreeAPI
  Kit.toTotalChowAPI Kit.toEulerOnAPI

variable {k : Type} [Field k] {X Y Z T : Space k}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma isolated_of_inj (inj : Function.Injective (ptMap f)) (x) : IsolatedAt f x :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ e => inj e⟩

lemma isolated_open (hf : OpenImm f) (x) : IsolatedAt f x :=
  isolated_of_inj hf.pt.injective x

variable [ChowBM k] [Biv (Space k)]

lemma eval_push [Good Y] [Good Z] {a : Z ⟶ Y} {b : T ⟶ X} {j : T ⟶ Z}
    (sq : IsPullback b j f a) (ha : BProper a) (α : Op f) (z : CH Z) :
    α.eval (push a z) = push b (α.act sq z) :=
  α.natural sq (.id_horiz _) ha (Category.comp_id _) (Category.comp_id _) sq.w _

variable [Orientation k]

abbrev pull [Good Y] (f : X ⟶ Y) : CH Y →ₗ[ℚ] CH X := (flatOp f).eval

variable [Good (pt k)] [Kit k] {d e : ℕ}

lemma pull_push [Good Y] [Good Z] {a : Z ⟶ Y} {b : T ⟶ X} {j : T ⟶ Z}
    (sq : IsPullback b j f a) (ha : BProper a) (hf : BFlat f d) (z : CH Z) :
    pull f (push a z) = push b (pull j z) := by
  rw [pull, eval_push sq ha, flatOp_act hf]

lemma pull_comp [Good Y] [Good Z] (hf : BFlat f d) (hg : BFlat g e)
    (z : CH Z) : pull (f ≫ g) z = pull f (pull g z) := by
  rw [pull, ← FlatBasic.flatOp_thenAs hg hf rfl, Op.thenAs_eval _ _ _ hf.rep]

lemma pull_fund [Good Y] (hf : BFlat f d) (hy : BFlat (toPt Y) e) :
    pull f (fundamental Y) = fundamental X :=
  (pull_comp hf hy (ptClass k)).symm

lemma pull_grade [Good Y] (hf : BFlat f 0)
    {i : ℤ} {y : CH Y} (hy : y ∈ grade Y i) : pull f y ∈ grade X i := by
  simpa using hf.degree.eval hy

lemma iso_fund [Good Y] (f : X ⟶ Y) [IsIso f] (hy : BFlat (toPt Y) d) :
    push f (fundamental X) = fundamental Y := by
  rw [← pull_fund (BSmooth.iso f).flat hy, pull, flatOp_iso]
  exact (BEquiv.iso f).push_op (.id_horiz _) _

variable [Good X] [Good Y]

lemma cost_ctl (hf : BFlat f d) (hy : BSmooth (toPt Y) e) (x) :
    localDegree f x (fundamental X) (fundamental Y) = (flatOp f).localDegree x := by
  rw [← pull_fund hf hy.flat]
  exact localDegree_eval hy.duality ..

omit [Kit k] in
lemma cost_smul (r : ℚ) {i : ℤ} {b : CH Y} (hb : Duality b i) (x) (a : CH X) :
    localDegree f x (r • a) b = r * localDegree f x a b := by
  rw [localDegree_act hb, localDegree_act hb, map_smul, map_smul, smul_eq_mul]

lemma cost_iso (f : X ⟶ Y) [IsIso f] (hy : BSmooth (toPt Y) d) (x) :
    localDegree f x (fundamental X) (fundamental Y) = 1 := by
  rw [cost_ctl (BSmooth.iso f).flat hy]
  exact LocalDegreeAPI.degree_open (.of_isIso _) _

lemma cost_open {j : Z ⟶ X} (hj : OpenImm j)
    {i : ℤ} {b : CH Y} (hb : Duality b i)
    (x) (iso : IsolatedAt f (x ≫ j)) (a : CH X) :
    localDegree (j ≫ f) x (pull j a) b = localDegree f (x ≫ j) a b := by
  have := hj.bsmooth.rep.source
  obtain ⟨α, rfl⟩ := hb.surj f a
  rw [pull, ← Op.thenAs_eval _ _ rfl hj.bsmooth.rep, localDegree_eval hb, localDegree_eval hb]
  change (α.thenOp (flatOp j)).localDegree x = _
  rw [LocalDegreeAPI.degree_comp _ _ (isolated_open hj _) iso,
    LocalDegreeAPI.degree_open hj, one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
