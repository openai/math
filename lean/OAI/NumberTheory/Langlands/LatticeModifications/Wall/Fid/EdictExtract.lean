module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.Separated

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
  [CycleAPI k] [CarrierAPI k] {X Y : Space k} [Good X] [Good Y]

/-- Nonzero local degree gives a bivariant over x evaluating to 1. -/
public lemma edict_extract
    {f : X ⟶ Y} {x : pt k ⟶ X} (closed : ClosedImm x)
    {c : CH X} {d : CH Y} {n} (hd : Duality d n) (h : localDegree f x c d ≠ 0) :
    ∃ ξ : Op x, ξ.eval c = ptClass k := by
  let y := x ≫ f
  have : Mono (pb.fst f y) := ⟨fun _ _ e => (pb.isPullback f y).hom_ext e (Subsingleton.elim ..)⟩
  have : Good (pb f y) := (BRep.of_good f) (pb.isPullback ..)
  let z := fiberBpt f x
  let s := ({bpt z} : Set (pb f y).Pt)
  let p := pb.fst f y
  have e : z ≫ p = x := rfl
  have cl : ClosedImm z := .of_comp (e.symm ▸ closed) (.of_mono p)
  have he : Set.range (ptMap z) = s := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)
    rintro _ ⟨w,rfl⟩
    rw [eq_basePt w]; exact rfl
  have hq : Carries z s := he ▸ cl.carries
  have : Good (locus s) := (locus.proper hq.closed).rep (.id_horiz _)
  let α : Op p := (Op.fromClass d y (ptClass _)).base (pb.isPullback f y).flip
  let β := flatOp (locus.incl s)
  have nh : β.eval (α.eval c) ≠ 0 := by
    intro hn
    apply h
    rw [localDegree_act hd,massAt_eq,← Op.base_eval,hn,map_zero]
  let γ := β.thenAs hq.bequiv.op hq.map_incl
  let δ := α.thenAs γ e
  have hn : δ.eval c ≠ 0 := by
    rw [Op.thenAs_eval _ _ _ (.of_good _),Op.thenAs_eval _ _ _ (.of_good _)]
    intro eq
    apply nh
    have pp := hq.bequiv.push_op (.id_horiz _) (β.eval (α.eval c))
    change push _ (hq.bequiv.op.eval _) = _ at pp
    rw [eq,map_zero] at pp
    exact pp.symm
  obtain ⟨q,hq⟩ := ptClass_span.2 (δ.eval c)
  change q • ptClass k = _ at hq
  have hqn : q ≠ 0 := fun eq => hn (by rw [← hq,eq,zero_smul])
  refine ⟨q⁻¹ • δ,?_⟩
  rw [Op.eval,Op.smul_act]
  change q⁻¹ • δ.eval c = _
  rw [← hq,inv_smul_smul₀ hqn]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
