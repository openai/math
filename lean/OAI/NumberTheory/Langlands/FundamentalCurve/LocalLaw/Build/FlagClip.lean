module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.MapRank
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip.Defect

/-!
# Action of invariant endomorphisms on the flag window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter MeasureTheory
section
variable {L : Type} [Lattice L] [Ranked L] {f : ℝ → L}

theorem Regular.img (h : Regular f) (F : RMap L) : Regular (fun t => F.img (f t)) :=
  h.map F.img 1 (by simpa using F.gap_img_le)

theorem Regular.pre (h : Regular f) (F : RMap L) : Regular (fun t => F.pre (f t)) :=
  h.map F.pre 1 (by simpa using F.gap_pre_le)

end

namespace Ground

variable {A : Ground} (F : RMap A.L)

theorem cutsImg (x y : Flag A) : FullCuts (fun t => F.img (x.cut t) ⊔ y.cut t) where
  toRegular := (x.regular.img F).sup y.regular
  bot := by
    filter_upwards [x.bot,y.bot] with _ h k
    rw [h,k,F.gc.l_bot,sup_idem]
  top := by filter_upwards [y.top] with _ h; rw [h,sup_top_eq]

theorem cutsPre (x y : Flag A) : FullCuts (fun t => F.pre (x.cut t) ⊓ y.cut t) where
  toRegular := (x.regular.pre F).inf y.regular
  bot := by filter_upwards [y.bot] with _ h; rw [h,inf_bot_eq]
  top := by
    filter_upwards [x.top,y.top] with _ h k
    rw [h,k,F.gc.u_top,inf_idem]

-- Usually A doesn't infer from F so provide explicitly.
def clip (A : Ground) (F : RMap A.L) : Clip (Flag A) where
  img x y := (cutsImg F x y).flag
  pre x y := (cutsPre F x y).flag

  le_img x y := Flag.le_iff.mpr fun _ => by rw [FullCuts.cut]; exact le_sup_right
  img_le x y := Flag.le_iff.mpr fun _ => by
    rw [FullCuts.cut,Flag.cut_sup]; exact sup_le_sup (F.img_le _) le_rfl
  pre_le x y := Flag.le_iff.mpr fun _ => by rw [FullCuts.cut]; exact inf_le_right
  le_pre x y := Flag.le_iff.mpr fun _ => by
    rw [FullCuts.cut,Flag.cut_inf]; exact inf_le_inf (F.le_pre _) le_rfl
  adj := by
    intro x y a b ha hb _
    apply mul_right_cancel₀ A.pos.ne'
    rw [Flag.gap_mul,Flag.gap_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [FullCuts.cut,FullCuts.cut,gap_sup_left (Flag.le_iff.mp ha t),
      gap_inf_right (Flag.le_iff.mp hb t), F.gap_img]

@[simp] theorem cut_img (x y : Flag A) (t) :
    ((A.clip F).img x y).cut t = F.img (x.cut t) ⊔ y.cut t :=
  (cutsImg F x y).cut t

@[simp] theorem cut_pre (x y : Flag A) (t) :
    ((A.clip F).pre x y).cut t = F.pre (x.cut t) ⊓ y.cut t :=
  (cutsPre F x y).cut t

variable (A)
-- A explicit!
theorem stationary (F : RMap A.L) : (A.clip F).Stationary where
  img_roll _ _ _ := Flag.eq fun _ => by simp
  pre_roll _ _ _ := Flag.eq fun _ => by simp

@[simp] theorem clip_one : A.clip 1 = 1 :=
  Clip.ext _ _ fun _ _ => Flag.eq fun _ => by simp


theorem clip_mul (F G : RMap A.L) : A.clip (F*G) = A.clip F * A.clip G := by
  refine Clip.ext _ _ fun x y => Flag.eq fun _ => ?_
  rw [Clip.mul_img, cut_img, cut_img, cut_img, RMap.mul_img,
    F.img_sup,sup_assoc,sup_eq_right.mpr (F.img_le _)]

theorem pay_mul (F : RMap A.L) (x : Flag A) (c) :
    (A.clip F).pay x c * A.vol = ∫ t, gap (F.img (x.cut (t+c))) (x.cut t) := by
  rw [Clip.pay, Flag.gap_mul]
  simp only [cut_img,Flag.cut_roll,gap_sup_left le_rfl]

end Ground
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
