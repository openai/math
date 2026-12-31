module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.BsRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Band
import OAI.NumberTheory.Langlands.LampPP
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
import OAI.NumberTheory.Langlands.LMS.Subsystem
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Automatic generation of generic LMS

A subsystem contains indicators at range cuts (via a shear).
If ranges dense, everything is forced. This applies on arithmetic
bundles of bounded slopes.
-/

namespace OAI.NumberTheory.Langlands

open LMS

namespace TFun

open Langlands

variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Abel D]
  [Measured D] [TensorMeasured D] [LengthComplete D]
  {F : TFun C D} {h : ∀ A : Row C, len D (F A.obj) = A.dim}
  (U : (F.flags h).Subsys) {A B : Row C}

private noncomputable def level (x : F.flags h A) (r : ℝ) : F.wireSys.pred A.obj :=
  (F.toFlag h A x).ge r

private theorem level_act (e : A.Iso B) (x : F.flags h A) (r : ℝ) :
    level ((F.flags h).act e x) r = F.wireSys.map e.hom (level x r) := by
  rw [level, F.toFlag_act, IsoA.ge_score]
  rfl

private theorem level_sum (s : A.Same B) (x : F.flags h A) (y : F.flags h B) (r : ℝ) :
    level ((F.flags h).sum s x y) r = F.wireSys.prod (level x r) (level y r) := by
  rw [level, F.toFlag_sum, IsoA.ge_score, Score.ge_prod]
  exact (F.pp_prod _ _).symm

private theorem level_sup (x y : F.flags h A) (r : ℝ) :
    level (x ⊔ y) r = level x r ⊔ level y r := by
  rw [level, map_sup, Score2.toScore_sup, Score.ge_sup]
  rfl

private theorem flag_scalar (A : Row C) (t : ℝ) :
    F.toFlag h A (shift 0 t) = Score2.constant t := by
  rw [F.toFlag_shift, F.toFlag_zero]
  apply Score2.ext
  change (Score.addConst (0 : Score (Sb (F A.obj))) t).ge = _
  rw [Score.addConst_eq_add, zero_add]
  rfl

private theorem level_scalar (A : Row C) (t r : ℝ) :
    level (shift 0 t : F.flags h A) r = if r ≤ t then ⊤ else ⊥ := by
  rw [level, flag_scalar]
  exact Score.ge_constant (L := Sb (F A.obj)) ..

private theorem level_ind (p : Sb (F A.obj)) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    level ((F.toFlag h A).symm (dilate t (.ind p))) r =
      if r ≤ 0 then ⊤ else if r ≤ t then p else ⊥ := by
  rw [level, OrderIso.apply_symm_apply, Score2.dilate_eq, Score2.toScore_scale,
      Score.ge_scale _ ht, Score2.toScore_ind, Score.ge_ind]
  simp only [div_le_iff₀ ht, zero_mul, one_mul]

private theorem indicator (s : A.Same B) (f : Mor A.obj B.obj) {t : ℝ} (ht : 0 < t) :
    U.has ((F.toFlag h B).symm (dilate t (.ind (F.map f).range))) := by
  let S := F.flags h
  let e := Row.Iso.shear s f
  let z := (F.toFlag h B).symm (dilate t (.ind (F.map f).range))
  let x := S.sum s (shift 0 t) (shift 0 0)
  have hx : U.has x := U.sum (U.shift (U.zero A) t) (U.shift (U.zero B) 0) s
  have eq : x ⊔ S.act e x = S.sum s (shift 0 t) z := by
    apply (F.toFlag h s.sum).injective
    apply Score2.ext
    ext r : 1
    change level _ _ = level _ _
    rw [level_sup, level_act, level_sum, level_sum]
    refine (F.wireSys.prod_sup_shear f _ _).trans ?_
    congr 1
    rw [level_scalar, level_scalar, level_ind _ ht]
    split_ifs
    · rw [top_sup_eq]
    · rw [top_sup_eq]
    · rw [bot_sup_eq]
      exact Mor.push_top _
    · rw [bot_sup_eq, F.wireSys.map_bot]
  have k := U.rest s (U.sup hx (U.act hx e))
  rwa [eq, S.rest_sum] at k


public theorem flags_forced
    (hd : Dense {p : Sb (F B.obj) | ∃ (A : Row C), A.Same B ∧
      ∃ f : Mor A.obj B.obj, (F.map f).range = p})
    (x : F.flags h B) : U.has x := by
  let i := F.toFlag h B
  let K := {z | U.has (i.symm z)}
  have hc : IsClosed K := (U.closed B).preimage (F.continuous_toFlag_symm h B)
  have hk : Dense K := by
    apply Score2.dense_of_ind
    · intro a ha b hb t _ _
      let a' : U.system B := ⟨i.symm a, ha⟩
      let b' : U.system B := ⟨i.symm b, hb⟩
      have hz : i.symm (interp a b t) = U.incl (interp a' b' t) := by
        rw [(U.incl.isometry B).interp]
        apply i.injective
        rw [OrderIso.apply_symm_apply, F.toFlag_interp]
        exact (congrArg₂ (fun a b => interp a b t) (i.apply_symm_apply a)
          (i.apply_symm_apply b)).symm
      change U.has _
      rw [hz]
      exact U.has_incl _
    · intro t
      rw [← flag_scalar (F := F) (h := h)]
      apply subset_closure
      change U.has ((F.toFlag h B).symm _)
      rw [OrderIso.symm_apply_apply]
      exact U.shift (U.zero B) t
    · intro p t ht
      rcases ht.eq_or_lt with rfl|ht
      · rw [zero_dilate, ← F.toFlag_zero h B]
        apply subset_closure
        change U.has ((F.toFlag h B).symm _)
        rw [OrderIso.symm_apply_apply]
        exact U.zero B
      refine (isClosed_closure.preimage (Score2.continuous_dilate_ind ht.le)).closure_subset ?_
      refine closure_mono ?_ (hd p)
      rintro _ ⟨A, s, f, rfl⟩
      exact subset_closure (indicator U s f ht)
  have : i x ∈ K := hc.closure_subset (hk _)
  exact i.symm_apply_apply x ▸ (show U.has (i.symm (i x)) from this)

end TFun

namespace ArithmeticIntersections.Arith

attribute [local instance] Measured.rows

variable (R : Arith) [BsClosed R] [Full R]

public theorem bs_generic_forced (U : (R.generic.pull R.bs.inclR).Subsys)
    {B} (x : R.generic.pull R.bs.inclR B) : U.has x := by
  let F := R.bs.inclR.toTFun.seq R.genT
  let e : (F.flags R.bs.inclR.dim).Embedding (R.generic.pull R.bs.inclR) :=
    (LMS.flags R.G).seqPull R.bs.inclR (R.genT.toMeasuredR R.gen_len_row)
  refine TFun.flags_forced (e.comap U) ?_ x
  refine fun p => closure_minimal ?_ isClosed_closure (IsDense.dense B.asB.bdl p)
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨A, f, hf, ha, -, hr, hl⟩ :=
    Bundle.Rational.exists_sub hp he B.boundedSlopes_asB
  have hm : (A.map B.asB.bdl f).Monic := (A.monic_map_iff _ _).mpr hf
  rcases lt_or_ge 0 A.rank with h|h
  · let D := (A.row h).asBs ha
    refine ⟨_, ⟨D, D.asB.bdl_same B.asB, f, rfl⟩, ?_⟩
    rw [dist_comm]
    have : rk (A.map B.asB.bdl f).range = A.rank := (len R.G).rk_monic hm
    exact (rdist_of_le hl).trans_lt (by rw [this]; linarith)
  · refine ⟨⊥, ⟨B, .rfl, 0, by simp⟩, ?_⟩
    rw [dist_comm]
    exact (rdist_of_le bot_le).trans_lt (by rw [Sb.rk_bot]; linarith)

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
