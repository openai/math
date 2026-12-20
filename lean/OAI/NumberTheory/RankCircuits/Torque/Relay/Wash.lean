/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Binary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace HX.Obj.Flag

def soap (a : ℝˢ) := max 0 (1/2-min 1 (max 0 a)/4)

lemma soap_range (a) : 0 ≤ soap a ∧ soap a ≤ 1 := by unfold soap; xtrop

lemma soap_eq {a} (p : 0 ≤ a) (q : a ≤ 1) : soap a = 1/2-a/4 := by
  rw [soap,max_eq_right p,min_eq_right q,max_eq_right (by linarith)]

def wash (X : V.Flag) (a) :=
  (X.scale (soap a) (by trop [soap_range a])).shift (1/2)

lemma wash_within {X : V.Flag} {a} (p : 0 ≤ a) (q : a ≤ 1) (b : X.box (1+a/2)) :
    (X.wash a).Within 0 1 := by
  refine ((Within.scale b (soap a) (by trop [soap_range a])).shift (1/2)).mono ?_ ?_ <;>
    rw [max_eq_left (soap_range a).1, soap_eq p q] <;> nlinarith

lemma wash_signal (X : V.Flag) (a) :
    ((X.signal.wash a).nd X)^2 = (G.res (soap a)-1/2)^2 * X.signal.nnorm^2 := by
  simp only [wash,signal,nd_def,nnorm_def,unitPt_shift,unitPt_scale]
  rw [Scale.res_div (by trop) (by trop) (by trop),Scale.res_neg]
  norm_num
  have p : 0 ≤ G.res (soap a) := by rtrop [soap_range a]
  flat X.unitPt
  rw [max_eq_left p, max_eq_left (by norm_num)]
  ring

lemma signal_box {X : V.Flag} (w : X.Within 0 1) : X.signal.box 1 :=
  ((w.scale 2).shift (-1)).mono (by norm_num) (by norm_num)

end HX.Obj.Flag

namespace Ink.Blur

variable {X Y : V.Flag}

lemma wash (h : Blur X Y) (a) : Blur (X.wash a) (Y.wash a) := by
  rw [Flag.wash,Flag.wash,Blur,Flag.nd_def,Flag.unitPt_shift,Flag.unitPt_shift,
    Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_shift_shift,Arena.Pt.d_smul]
  xrtrop [Flag.soap_range a]

lemma rinsed {a : ℝˢ} (p : 0 ≤ a) (q : a ≤ 1) (f : a ≺ 1)
    (h : Blur X Y.signal) (w : Y.Within 0 1) : Blur (X.wash a) Y := by
  refine (h.wash a).trans ?_
  have c : G.res (Flag.soap a)-1/2 ≺ 1 := by
    xrtrop [Flag.soap_eq p q]
  rtrop [Y.wash_signal a,((Flag.signal_box w).unitPt G.mod_one).norm_sq,
    V.mass_unitView_le]

end Ink.Blur

namespace HX.Obj.Flag

lemma pair_wash (X Y : V.Flag) (a) :
    X.npair (Y.wash a) = G.res (soap a) * X.npair Y + X.ntr/2 := by
  simp only [wash,npair_def,ntr_def,unitPt_shift,unitPt_scale]
  rw [Scale.res_div (by trop) (by trop) (by trop)]
  norm_num
  have p : 0 ≤ G.res (soap a) := by rtrop [soap_range a]
  flat X.unitPt Y.unitPt
  rw [max_eq_left p]; ring

lemma match_wash {X Y A B : V.Flag}
    (h : X.npair A - Y.npair A =ₐ[2] X.npair B - Y.npair B) (a) :
    X.npair (A.wash a) - Y.npair (A.wash a) =ₐ[2]
      X.npair (B.wash a) - Y.npair (B.wash a) := by
  simp only [pair_wash]
  have z := h.mul_left (show G.res (soap a) ≼ₐ[2] 1 from by rtrop [soap_range a])
  xtrop only [z]
