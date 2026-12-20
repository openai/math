/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Loft
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

@[trop_unfold] abbrev bite (X Y : V.Flag) := X.ntail Y 0

lemma bite_smul (a : V.Aut) (X Y : V.Flag) :
    bite (a • X) (a • Y) = bite X Y := by
  rw [bite,Flag.ntail,unit_smul,unit_smul,(V.unitView.act a).tail]


variable {X Y Z W : V.Flag} {z : G.R}


lemma bite_self (X : V.Flag) : bite X X = 0 := by
  have e := X.unitPt.tail_le_d X.unitPt; rw [Pt.d_self] at e
  trop only [e]

lemma nd_bite (X Y : V.Flag) :
    X.nd Y ^ 2 = bite X Y ^ 2 + bite Y X ^ 2 := by
  simp only [bite,Flag.nd_sq_chord,Flag.ntail_sq_pond,Flag.chordSq,add_div]

lemma bite_triangle (X Y Z : V.Flag) :
    bite X Z ≤ bite X Y + bite Y Z := by
  simpa only [add_zero] using X.unitPt.tail_triangle Y.unitPt Z.unitPt 0 0

private lemma bite_slide (h : Mist z X Z) (k : Mist z Y W) :
    bite X Y ≤ₐ[z] bite Z W := by
  trop only [h,k.symm,bite_triangle X Z Y,bite_triangle Z W Y,
    X.unitPt.tail_le_d Z.unitPt,W.unitPt.tail_le_d Y.unitPt]

lemma mist_bite (h : Mist z X Z) (k : Mist z Y W) :
    bite X Y =ₐ[z] bite Z W := by trop only [bite_slide h k,bite_slide h.symm k.symm]


local notation "πr" => G.res (Q 1000000)
local notation "B" => G.res (Q 1200)

lemma of_square {a b k : G.R} (pb : 0 ≤ b) (h : a^2 ≤ₐ[k] b^2) : a ≤ₐ[k] b := by
  have l : (max (a-b) 0)^2 ≤ max (a^2 - b^2) 0 := by cash [a-b]
  trop only [h,l]

private lemma owe_to_bite (hx : Loft X) (hy : Loft Y) {r : G.R} (hr : r ≺ₐ[πr] 1)
    (h : ∀ t, t ≤ 0 → X.nowe Y t ≤ Z.nowe W t + r) :
    bite X Y ≤ₐ[2] bite Z W := by
  have b : 0 ≤ B := by rtrop only [hx.le]

  have m : G.Mod (Q 1200) := by trop only [hx.le]
  have hb : X.unitPt.tail Y.unitPt (-2 * B) = 0 :=
    (hx.box.unitPt m).tail_zero (hy.box.unitPt m) (by cash)
  unfold Flag.nowe at h
  have d := Scale.mean_value_sq (show -2 * B ≤ 0 by cash)
    (fun t => X.unitPt.tail Y.unitPt t ^ 2 - Z.unitPt.tail W.unitPt t ^ 2 - 2*r*t)
    (by legal) V.unitView.mass (by
      intro a b _ ab ub
      cash only [ab,h a (ab.trans ub),
        X.unitPt.tail_sq_upper Y.unitPt a b,Z.unitPt.tail_sq_lower W.unitPt a b])
  rw [hb] at d
  have sq : bite X Y ^ 2 ≤ₐ[2] bite Z W ^ 2 := by rtrop only [d,hr,hx.le]
  exact of_square (by trop only) sq



private def fee (Y : V.Flag) (f : V.End) (t : G.R) :=
  Y.unitPt.leak f (Y.unitPt.shift (-t))

private lemma fee_owe (Y : V.Flag) (f : V.Aut) (t) :
    fee Y f.hom t = (f • Y).nowe Y t := by
  rw [fee,Arena.Obj.leak_eq_owe (V:=V.unitView) (W:=V.unitView) f rfl,
    Pt.owe_shift_right,zero_sub,neg_neg, Flag.nowe,unit_smul,Arena.Obj.act_eq]

private lemma fee_zero (Y : V.Flag) (f) :
    fee Y f 0 = Y.unitPt.leak f Y.unitPt := by simp [fee]

private lemma fee_small (Y : V.Flag) (f : V.Aut) {t} (ht : t ≤ 0) :
    fee Y f.hom t ≤ fee Y f.hom 0 := by
  rw [fee_owe,fee_owe]
  exact Pt.owe_mono _ _ _ _ le_rfl le_rfl ht

private lemma fee_left (Y : V.Flag) (f g : V.End) (t) :
    fee Y (f*g) t ≤ fee Y g t + fee Y f 0 := by
  rw [fee_zero,← Pt.leak_shift _ _ _ (-t)]
  exact Pt.leak_comp Y.unitPt g (Y.unitPt.shift (-t)) f (Y.unitPt.shift (-t))

private lemma fee_right (Y : V.Flag) (f g : V.End) (t) :
    fee Y (f*g) t ≤ fee Y g 0 + fee Y f t := by
  rw [fee_zero]; exact Pt.leak_comp Y.unitPt g Y.unitPt f (Y.unitPt.shift (-t))

private lemma fee_sum (Y : V.Flag) (f g) (t) :
    fee Y (f+g) t ≤ fee Y f t + fee Y g t := Pt.leak_add ..

private lemma fee_sub (Y : V.Flag) (f g) (t) :
    fee Y (f-g) t ≤ fee Y f t + fee Y g t := by
  rw [sub_eq_add_neg,← (show fee Y (-g) t = fee Y g t from Pt.leak_neg ..)]
  exact fee_sum ..



lemma bite_factor (hy : Loft Y) {a f g h j : V.Aut} {b c : V.End}
    (ha : Bye Y a.hom) (hg : Bye Y g.hom) (hj : Bye Y j.hom)
    (hb : Bye Y b) (hc : Bye Y c)
    (eq : a.hom * (f.hom - g.hom) = b * (h.hom - j.hom) * c) :
    bite (f • Y) Y ≤ₐ[2] bite (h • Y) Y := by
  have cmp : bite ((a*f) • Y) Y ≤ₐ[2] bite (h • Y) Y := by
    apply owe_to_bite (hy.move _) hy
      (r:=fee Y a.hom 0 + fee Y g.hom 0 + fee Y j.hom 0 + fee Y b 0 + fee Y c 0)
    · unfold Bye at *
      simp only [fee_zero]
      trop only [ha,hg,hj,hb,hc]
    intro t ht
    rw [← fee_owe,← fee_owe,Iso.hom_mul,← sub_add_cancel f.hom g.hom,
      mul_add,eq]
    apply le_trans (fee_sum ..)
    linarith only [fee_left Y a.hom g.hom t, fee_small Y g ht,
      fee_right Y (b * (h.hom - j.hom)) c t,
      fee_left Y b (h.hom - j.hom) t,fee_sub Y h.hom j.hom t,
      fee_small Y j ht]
  rw [← bite_smul a,← mul_smul]
  exact (mist_bite (.refl _) ((ha.mist hy).mono (by trop))).le.trans cmp
