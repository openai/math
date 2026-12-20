/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLWindow
public import OAI.NumberTheory.RankCircuits.Lens.HSlice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
variable {X : C.Obj} {Y : H.Obj} {B : G.R} {R : X.Sub → Y.Sub}
variable {s : Slot} {P : RadialView X} {E : RadialView Y}

open RateGrid
open scoped Tally

namespace VLWindow

private theorem telescope (V Q : Y.Sub) (d : G.R) :
    V.leak (Q ⊔ Y.rollIm d) = N G * avg G (fun i =>
      V.leak (Q ⊔ Y.rollIm (d * G.res' (r i) (by trop [bounds i]))) -
        V.leak (Q ⊔ Y.rollIm (d * G.res' (l i) (by trop [bounds i])))) := by
  let f (x : ℝˢ) := V.leak (Q ⊔ Y.rollIm (d * G.res' (min (max x 0) 1) (by trop)))
  have fl (i : Index G) : f (l i) = V.leak (Q ⊔ Y.rollIm (d * G.res (l i))) := by
    obtain ⟨_,_,_,_⟩ := bounds i
    unfold f Scale.res'; rw [max_eq_left (by trop),min_eq_left (by trop)]
  have fr (i : Index G) : f (r i) = V.leak (Q ⊔ Y.rollIm (d * G.res (r i))) := by
    obtain ⟨_,_,_,_⟩ := bounds i
    unfold f Scale.res'; rw [max_eq_left (by trop),min_eq_left (by trop)]
  unfold Scale.res'
  simp only [← fl,← fr]
  rw [← RateGrid.telescope f]
  simp [f,Scale.res']

variable {Q : Y.Sub} {lo hi : G.R}

theorem fee_upper (w : VLWindow s E Q lo hi) (h : RadialModel B R s P E)
    (s₀ : s.InRange G) (p : 0 ≤ hi) (U : X.Sub) :
    (R U).leak Q ≤ hi * P.hl s U := by
  have t := telescope (R U) Q (hi * s.hrate G)
  rw [sup_eq_left.mpr (by rw [s₀.hrate]; exact w.upper_all h.hot)] at t
  have lp : Legal P := h.cold.legal
  have d0 : 0 ≤ hi * s.hrate G := mul_nonneg p (s.hrate_nonneg G)
  rw [t,RadialView.hl]
  focus_sum
  unfold Scale.res'
  intro i
  obtain ⟨l0,lr,r1,_⟩ := bounds i
  have l1 := lr.le.trans r1
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.step_upper (r:=hi * s.hrate G * G.res (r i))
      (mul_nonneg d0 (by rtrop)) (mul_le_mul_of_nonneg_left (by rtrop) d0)
      (w.stable _) (w.upper_cut s₀ h.hot l0 l1) U)
    (N_pos G).le)
  rw [← mul_sub, ← mul_assoc, mul_left_comm (N G), mul_comm (N G), step, mul_one,mul_assoc]

end VLWindow

namespace RadialView

/-- Right mesh sample version of hl'. -/
def hlR (P : RadialView X) (s : Slot) (U : X.Sub) :=
  s.hrate G * avg G (fun i => (U ⊓ (P (s.fcut (r i))).range).dim)

@[legal] theorem legal_hlR : Legal (@hlR G _ C) := by unfold hlR; legal

theorem On.hlR_nonneg (p : P.On s.a s.b) (U : X.Sub) : 0 ≤ P.hlR s U := by
  have lp : Legal P := p.legal
  unfold hlR; focus_sum
  intro; exact mul_nonneg (s.hrate_nonneg G) (Obj.Sub.dim_nonneg _)

theorem On.hlR_eq (p : P.On s.a s.b) (U : X.Sub) :
    P.hlR s U = P.hl' s U - s.hrate G * (N G)⁻¹ * U.dim := by
  rw [hlR,p.hl'_lag,add_sub_cancel_right]

end RadialView

namespace VLWindow
variable {Q : Y.Sub} {lo hi : G.R}

theorem fee_lower (w : VLWindow s E Q lo hi) (h : RadialModel B R s P E)
    (s₀ : s.InRange G) (b : lo * s.hrate G ≤ B) (U : X.Sub) :
    lo * P.hlR s U ≤ (R U).leak Q := by
  rcases le_total lo 0 with p|p
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg p (h.cold.hlR_nonneg U)) ((R U).leak_nonneg Q)
  have lp : Legal P := h.cold.legal
  have d0 : 0 ≤ lo * s.hrate G := mul_nonneg p (s.hrate_nonneg G)
  apply le_trans _ (Obj.Sub.leak_anti_right (R U) (le_sup_left (b:=Y.rollIm (lo * s.hrate G))))
  rw [telescope,RadialView.hlR]
  focus_sum
  unfold Scale.res'
  intro i
  obtain ⟨l0,lr,r1,_⟩ := bounds i
  have rb := le_trans (mul_le_of_le_one_right d0 (show G.res (r i) ≤ 1 by rtrop)) b
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h.step_lower (l:=lo * s.hrate G * G.res (l i)) (mul_nonneg d0 (by rtrop))
      (mul_le_mul_of_nonneg_left (by rtrop) d0) rb
      (w.lower_cut s₀ p (l0.trans lr.le) r1) U)
    (N_pos G).le)
  conv_rhs =>
    rw [← mul_sub, ← mul_assoc, mul_left_comm (N G), mul_comm (N G), step, mul_one,mul_assoc]

end VLWindow
end OAI.NumberTheory.RankCircuits.Square
