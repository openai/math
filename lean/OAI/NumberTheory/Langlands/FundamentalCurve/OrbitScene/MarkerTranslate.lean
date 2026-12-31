module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.SceneSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.DepthPair
import OAI.NumberTheory.Langlands.Profile.CoverTranslate
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw

/-! Balanced markers, including translates. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith Profile

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}

structure Balanced (l : t.Label G) (v : Option Nat.Primes) (s u w : ℝ)
    (A C : Profile G) : Prop where
  ok : l.BraidOK w 0 A C
  pos : 0 < A.mass
  lower {M} : l.Record w A C M → ∀ ⦃j⦄, j = v ∨ j = none → ∀ e : (B.compact j).Eval,
    e.trace M s = t.mult * A.mass * max s 0
  upper {M} : l.Record w A C M → ∀ j (e : (B.compact j).Eval), e.Done M u
  outside {M} : l.Record w A C M → ∀ ⦃j⦄, j ≠ v → j ≠ none →
    ∀ e : (B.compact j).Eval, e.Done M 0

variable [B.R.NeutralTensor] {l : t.Label G} {m : PrimeMotion B.P G} (h : OrbitScene l m)

include h

theorem right_ok {A C w} (ok : l.BraidOK w 0 A C)
    (ha : IsGroupTest A.toFun) (hc : IsGroupTest C.toFun) (z) :
    l.BraidOK w 0 (A.right z) (C.right z) where
  prior := ok.prior
  left := h.prep.smooth (h.smooth_right ha z)
  right := h.prep.smooth (h.smooth_right hc z)
  apart := by rw [← right_inf, ok.apart, right_zero]
  broad := by simpa only [zero_add, mass_add, mass_right] using ok.broad

open TimeGroup

private theorem amp_depth {v : B.R.Place} (e : v.Eval) {b : Profile G}
    (hb : b.ContactTest) (z) :
    m.contactDepth e (b.amplify z) = ENNReal.ofReal (scale z) * m.contactDepth e b :=
  h.contact.depth_smul e (h.contact.cone hb) (scale_pos z).le

theorem balanced [B.Valid] [SlopeKit B.R] [HaveDepthPair] (v) {s u : ℝ} (hs : 0 < s)
    (hu : s < u) :
    ∃ w A C, Balanced l v s u w A C ∧ ∀ z : TimeGroup G,
      Balanced l v (scale z * s) (scale z * u) w (A.right z) (C.right z) := by
  obtain ⟨b,d,p⟩ := exists_depthPair h.level v hs hu
  obtain ⟨w,A,C,ok,pos,ha,hc,_,lo,hi⟩ := h.braid.marker p.left p.right p.covers
  suffices hh : ∀ z : TimeGroup G, Balanced l v (scale z * s) (scale z * u) w
      (A.right z) (C.right z) from ⟨_,_,_, by simpa using hh 1, hh⟩
  intro z
  have good := h.right_ok ok ha hc z
  have hb : (b.amplify z).ContactTest := p.left.smul _
  have hd : (d.amplify z).ContactTest := p.right.smul _
  have conj (y) : (z * y * z⁻¹).1 = y.1 := by
    change z.1 * y.1 * z.1⁻¹ = y.1
    rw [mul_comm z.1, mul_inv_cancel_right]
  have l' := right_covers_grow z (fun y => p.left_eq (conj y)) lo
  have u' := right_covers_upper z (fun y => p.right_eq (conj y)) hi
  refine ⟨good, by rw [mass_right]; exact pos, ?_, ?_, ?_⟩
  · intro _ r j hj e
    apply h.record_lower e good.left good.right good.width.2.1 r hb l'
    rw [amp_depth h e p.left, ENNReal.ofReal_mul z.scale_pos.le]
    exact mul_le_mul_right (p.lower hj e) _
  · intro _ r j e
    apply h.record_upper e good r hd u'
    rw [amp_depth h e p.right, ENNReal.ofReal_mul z.scale_pos.le]
    exact mul_le_mul_right (p.upper _ e) _
  · intro _ r j n n' e
    apply h.record_upper e good r hd u'
    rw [amp_depth h e p.right, p.outside n n', mul_zero, ENNReal.ofReal_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
