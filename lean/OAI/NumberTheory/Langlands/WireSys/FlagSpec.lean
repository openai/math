module

public import OAI.NumberTheory.Langlands.WireSys.Flag
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.WireSys.FlagOps
public import OAI.NumberTheory.Langlands.ObsBasic

/-! Specialization preserves tensor of flags exactly. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S T R : WireSys C} {X Y : C}

namespace Spec

variable (f : S.Spec T)

def rankMono (X : C) : RankMono (S.pred X) (T.pred X) where
  toFun := f.sp
  monotone := f.mono
  map_top := f.sp_top
  map_bot := f.sp_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := by rw [f.rk_sp, one_mul]

lemma sp_lcyl (X : C) (q : S.pred Y) :
    f.sp (S.ten.lcyl X q) = T.ten.lcyl X (f.sp q) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, f.sp_map_iso, f.sp_cyl]

lemma sp_rect [S.Independent] [T.Independent] (p : S.pred X) (q : S.pred Y) :
    f.sp (S.ten.rect p q) = T.ten.rect (f.sp p) (f.sp q) := by
  refine eq_of_le_of_rk_ge ?_ (by simp [rk_rect])
  rw [TensorPP.rect, TensorPP.rect, ← f.sp_cyl, ← f.sp_lcyl]
  exact f.sp_inf_le ..

variable [S.Complete] [T.Complete] (x : S.Flag X)

def flag : T.Flag X := (f.rankMono X).mapScore2 x

@[simp] lemma ge_flag (r : ℝ) : (f.flag x).ge r = f.sp (x.ge r) := rfl

@[simp] lemma law_flag : (f.flag x).law = x.law := by
  refine ((f.rankMono X).law_mapScore x.toScore).trans ?_
  exact one_smul _ _

lemma dist_flag_le (y : S.Flag X) : dist (f.flag x) (f.flag y) ≤ dist x y := by
  refine ((f.rankMono X).dist_le x y).trans_eq ?_
  simp [rankMono]

lemma flag_zero : f.flag (X := X) 0 = 0 := (f.rankMono X).mapScore2_zero

lemma flag_trans (e : IsoA X Y) :
    f.flag (S.trans e x) = T.trans e (f.flag x) :=
  T.flag_ext fun _ => f.sp_map_iso e _

lemma flag_tensor [S.Independent] [T.Independent] (y : S.Flag Y) :
    f.flag (S.tensor x y) = T.tensor (f.flag x) (f.flag y) := by
  have h : (T.tensor (f.flag x) (f.flag y)).toScore ≤ (f.flag (S.tensor x y)).toScore := by
    rw [score_tensor, IndepPair.tensor_le_iff]
    intro a b
    rw [ge_flag, ge_flag, ge_flag, pair_rect, ← sp_rect]
    exact f.mono ((S.pair X Y).rect_le_ge_tensor ..)
  apply Eq.symm
  refine T.flag_ext fun r => eq_of_le_of_rk_ge (h r) ?_
  rw [← Score.law_real_Ici, ← Score.law_real_Ici, law_flag, score_tensor, score_tensor,
    IndepPair.law_tensor, IndepPair.law_tensor, law_flag, law_flag]

end Spec

variable [S.Complete] [T.Complete] [R.Complete] (x : S.Flag X)

@[simp] lemma Spec.comp_flag (f : S.Spec T) (g : T.Spec R) :
    (g.comp f).flag x = g.flag (f.flag x) := R.flag_ext fun _ => rfl

namespace Emb

variable (f : S.Emb T)

def flag (x : S.Flag X) : T.Flag X := f.spec.flag x

@[simp] lemma spec_flag : f.spec.flag x = f.flag x := rfl

@[simp] lemma ge_flag (r : ℝ) : (f.flag x).ge r = f (x.ge r) := rfl

lemma isometry_flag : Isometry (f.flag (X := X)) := by
  refine Isometry.of_dist_eq fun a b => ?_
  exact ((f.rankHom X).dist_mapScore2 a b).trans (by simp)

lemma flag_trans (e : IsoA X Y) :
    f.flag (S.trans e x) = T.trans e (f.flag x) :=
  f.spec.flag_trans x e

lemma flag_tensor [S.Independent] [T.Independent] (y : S.Flag Y) :
    f.flag (S.tensor x y) = T.tensor (f.flag x) (f.flag y) :=
  f.spec.flag_tensor x y

@[simp] lemma comp_flag (g : T.Emb R) : (g.comp f).flag x = g.flag (f.flag x) :=
  R.flag_ext fun _ => rfl

end Emb
end OAI.NumberTheory.Langlands.WireSys
