module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Duplicate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Reindexing image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable [T.product.Valid] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [LevelSourceAPI] [T.unary.Attained]

private theorem eliminate_last [Subsingleton J] (f : I ↪ J)
    {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    ∃ q, T.reindex f q = p := by
  obtain ⟨q,rfl⟩ := T.product.axis_surjective y p
  have fixz (z : T.Z) : T.D.action.act z q = q := by
    have h := T.mem_const.mp hp z
    change (T.product.action J).act (T.here y z) _ = _ at h
    rw [T.product.act_axis, T.here_self] at h
    exact (T.axis y).injective h
  have hc := (T.full_clear (T.D.sub.incl q)).mpr ⟨q.property, fun z => by
    rw [T.D.eval_incl, fixz]⟩
  obtain ⟨w,hw⟩ := (B.R.exists_sub_nGen_iff ..).mpr hc
  have hm : q = T.unary.map w.incl ⊤ := by
    apply T.D.sub.incl.injective
    rw [← hw]
    exact (Mor.push_top _).symm
  refine ⟨(T.prod I).map w.incl ⊤, ?_⟩
  rw [hm, RawPP.Hom.app_map, RawPP.Hom.app_top, RawPP.Hom.app_map, RawPP.Hom.app_top]

variable [RankQuotients.{0}] [T.SecantLaws]

theorem eliminate {J : Type} [Finite J] (f : I ↪ J) {p : (T.prod J).pred X}
    (hp : ∀ y ∉ Set.range f, (T.const y).mem p) : ∃ q, T.reindex f q = p := by
  by_cases h : Function.Surjective f
  · let e := Equiv.ofBijective f ⟨f.injective,h⟩
    have he : e.symm.toEmbedding.trans f = .refl J := by
      ext j
      exact e.apply_symm_apply j
    exact ⟨T.reindex e.symm.toEmbedding p, by rw [← Emb.comp_app,← T.reindex_trans,he,
      T.reindex_refl, Emb.id_app]⟩
  obtain ⟨y,hy⟩ := not_forall.mp h
  let K := { j // j ≠ y }
  cases isEmpty_or_nonempty K
  · have : Subsingleton J := by
      have h (j : J) : j = y := Classical.byContradiction fun n => isEmptyElim (⟨j,n⟩ : K)
      exact ⟨fun a b => (h a).trans (h b).symm⟩
    exact eliminate_last f (hp y hy)
  let k : K ↪ J := Function.Embedding.subtype _
  let g : I ↪ K :=
    ⟨fun i => ⟨f i, fun he => hy ⟨i,he⟩⟩, fun _ _ e => f.injective (congrArg k e)⟩
  obtain ⟨q,rfl⟩ := Duplicate.eliminate k (fun j hj => ⟨⟨j,hj⟩,rfl⟩) (hp y hy)
  have small : Nat.card K < Nat.card J := Finite.card_subtype_lt (x := y) (not_not.mpr rfl)
  have hq (j : K) (hj : j ∉ Set.range g) : (T.const j).mem q := by
    apply T.mem_const.mpr
    intro z
    apply (T.reindex k).injective
    rw [← T.actAt_reindex]
    exact T.mem_const.mp (hp _ (by rintro ⟨i,e⟩; exact hj ⟨i,k.injective e⟩)) z
  obtain ⟨q',rfl⟩ := eliminate g hq
  exact ⟨q',show T.reindex (g.trans k) _ = _ from by rw [T.reindex_trans, Emb.comp_app]⟩
termination_by Nat.card J
decreasing_by exact small

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
