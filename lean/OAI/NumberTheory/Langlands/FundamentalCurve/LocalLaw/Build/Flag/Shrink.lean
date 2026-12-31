module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.FlagClip
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Shrinking a flag by m
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

namespace Flag

variable {A : Ground}

def shrink (x : Flag A) (m : ℝ) : Flag A := ⟨_,x.bounded.scale m⁻¹⟩

variable {m : ℝ} (h : 0 < m)
include h

theorem cut_shrink (x : Flag A) (t) :
    (x.shrink m).cut t = x.cut (m*t) := by
  simp [cut,shrink,Score.ge_scale _ (inv_pos.mpr h),mul_comm]

theorem shrink_rank (x : Flag A) : rk (x.shrink m) = rk x / m := by
  simp only [rank,shrink,Score.mean_scale _ (inv_pos.mpr h).le]
  ring

theorem shrink_blend (p : Fraction) (x y : Flag A) :
    blend p (x.shrink m) (y.shrink m) = (blend p x y).shrink m :=
  let u := x.score.realizes_fst y.score
  let v := x.score.realizes_snd y.score
  have k := (inv_pos.mpr h).le
  Flag.ext ((mix_on (x := x.shrink m) (y := y.shrink m)
    (u.scale k) (v.scale k) p).eq_of ((mix_on u v p).scale k) (fun _ => by ring))

theorem shrink_gap (x y : Flag A) :
    gap (x.shrink m) (y.shrink m) = gap x y / m := by
  have e : x.shrink m ⊓ y.shrink m = (x ⊓ y).shrink m :=
    Flag.eq fun _ => by simp [cut_shrink h]
  rw [gap,e,shrink_rank h,shrink_rank h,gap,sub_div]

theorem shrink_pay (x : Flag A) (f : RMap A.L) (c : ℝ) :
    (A.clip f).pay (x.shrink m) c = (A.clip f).pay x (m*c)/m := by
  have e : (A.clip f).img (roll c (x.shrink m)) (x.shrink m) =
      ((A.clip f).img (roll (m*c) x) x).shrink m :=
    Flag.eq fun _ => by simp [cut_shrink h,mul_add]
  rw [Clip.pay,e,shrink_gap h]
  rfl

theorem shrink_pay_list {I} (x : Flag A) (f : I → RMap A.L) (l : List I) (c : ℝ) :
    let b := (l.map (fun i => A.clip (f i))).prod
    b.pay (x.shrink m) c = b.pay x (m*c)/m := by
  have e : (l.map (fun i => A.clip (f i))).prod = A.clip (l.map f).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Ground.clip_mul]
  dsimp only
  rw [e]
  exact shrink_pay h _ _ _

end Flag
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
