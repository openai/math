module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Audible
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AirCalm
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Credit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# From scores to cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

omit [NeutralTensor R] in
private lemma priced {E : R.Bundle} {x : E.Cut} (h : Credit E (-3) x) :
    ((-3*E.rank : ℝ) : EReal) ≤ E.d x := by
  refine le_trans ?_ h.le
  have e : rk x ≤ E.rank := (rk_mono le_top).trans_eq (Sb.rk_top _)
  exact EReal.coe_le_coe_iff.mpr (by linarith)

namespace Dial

variable {m : ℕ} {s : Spin} (d : Dial T (Grid s) U W) (F : BS W)
variable (pz : Leaf T (Twin m) Z)
variable (p : Leaf T A X) (k : A → Fin s.d → ℤ)
variable (H : Axes R)

omit [Coherent R] in
private lemma slide_s (x : W.Cut) (t : Grid s) :
    ∃ e : Link (Z ⊗ᵣ W) (Z ⊗ᵣ W), ∀ u,
      e.iso.hom.push ((d.sensor x pz).x u) = (d.sensor x pz).x (u*t) := by
  refine ⟨d.lever pz (skewTo t), fun u => ?_⟩
  change _ = d.swipe x pz _
  simp_rw [mul_zpow]
  rw [swipe, d.lever_mul]
  exact (Mor.seq_push ..).symm

private lemma both_s (g : Grid s) (t : ℝ) :
    (d.both F pz (skewTo g)).s.ge t =
      (d.sensor (F.s.ge t) pz).x 1 ⊔ (d.sensor (F.s.ge t) pz).x g := by
  rw [both,sup_s,Score.ge_sup,slide_ge,ge_zero_tensor]
  refine congrArg₂ (· ⊔ ·) ?_ rfl
  change _ = d.swipe _ _ _
  simp_rw [one_zpow]
  rw [swipe,d.lever_one]
  exact (Mor.aid_push ..).symm

private lemma good_s {l : Lens} (hr : (H l.f).E.rank = l.f)
    (t : ℝ) (g : Grid s) (a : ℝ)
    (low : ∀ g, Credit (Z ⊗ᵣ W).b (-3) ((d.sensor (F.s.ge t) pz).x g))
    (q : CoverBill ((H l.f).E.tensor (Z ⊗ᵣ W).b) (F.sur t + a)
      ((d.sensor (F.s.ge t) pz).pool H l))
    (hit : a + l.gap ≤ d.interested F pz (skewTo g) t) :
    (d.sensor (F.s.ge t) pz).Good H l := by
  have rz := (pz ⊗ₚ d.leaf).rank
  have rf : ((H l.f).E.tensor (Z ⊗ᵣ W).b).rank = l.f :=
    (R.rank_tensor ..).trans ((congrArg₂ (· * ·) hr rz).trans (mul_one _))
  refine ⟨rz, d.slide_s pz _, ?_, ?_, g, ?_⟩
  · intro u
    have h := priced (low u)
    rw [rz] at h
    norm_num at h
    exact h
  · have h := priced q.2
    rw [rf] at h
    exact h
  · have hl : 0 < l.f := by
      unfold Lens.f
      exact mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt l.big)) l.pos
    have h := q.1
    rw [nrk,Sb.rk_top] at h
    change _ / ((H l.f).E.tensor (Z ⊗ᵣ W).b).rank ≤ _ at h
    rw [rf,div_le_iff₀ hl] at h
    rw [mul_comm]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hl.le)
    rw [interested,sur,nrk,(Z ⊗ᵣ W).rk_top,rz,div_one,both_s] at hit
    linarith

variable {d F pz p k H}

lemma Chorus.ready {i : Ink T} [i.Good] {l : Lens}
    (h : d.Chorus F pz p k H i l) (hg : l.gap ≤ 0.0005)
    (hu : 1000000 ≤ s.u) (hr : (H l.f).E.rank = l.f) :
    ∃ x, d.Ready x pz p k H i l := by
  have up : 0 < s.u := by linarith
  obtain ⟨g,hg'⟩ := h.pulse
  have total := (h.short.add (h.long.scale (show 0 ≤ s.u^8 by positivity))).add
    ((Allowance.thin F (show 0 ≤ 1/s.u^4 by positivity)).scale
      (show 0 ≤ 4*s.u^3 by positivity))
  have loud : 2*(0.0001 + s.u^8*(10/s.u^9) + 4*s.u^3*(1/s.u^4) + 0.001) < 0.004 := by
    field_simp
    linarith
  obtain ⟨t,ht,c,⟨e,f,⟨a,b',sh,⟨b,lo,rfl⟩,ha,hb⟩,⟨_,rfl,rfl⟩,he,hf⟩,hc⟩ :=
    total.audible h.cap (loud.trans_le hg')
  have c1 : c ≤ 1 := by linarith [d.interested_le_one F pz (skewTo g) t]
  refine ⟨F.s.ge t, ?_, Air.calm h.air (by linarith) t (hf.trans c1),
    d.good_s F pz H hr t g a (h.low _ ht) sh (by linarith), ?_, ?_⟩
  · rw [← Bundle.d_ne_bot]
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (priced (h.credit t ht)))
  · intro v hv
    refine (lo v hv).1.trans ?_
    rw [sur,nrk,W.rk_top,d.leaf.rank,div_one]
    gcongr
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hb.trans (he.trans c1)
  · exact fun v hv => priced (lo v hv).2

end Dial

lemma Sings.decodes {H : Axes R} (h : Sings H)
    (ranks : ∀ a, 0 < a → (H a).E.rank = a) : Decodes H := by
  intro m hm
  obtain ⟨l,S,hg,k⟩ := h m hm
  refine ⟨l,max S 1000000,?_⟩
  intro s hs hu T i _ hi A X Z pz p f hf
  obtain ⟨hu,hb⟩ := max_le_iff.mp hu
  obtain ⟨U,W,d,F,c⟩ := k s hs hu i hi pz p f hf
  exact ⟨U,W,d,c.ready hg hb (ranks _ (mul_pos
    (by exact_mod_cast Nat.zero_lt_of_lt l.big) l.pos))⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
