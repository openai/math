module

public import OAI.NumberTheory.ShaFiniteness.Arch.Fill

/-!
# Rational representatives
-/

@[expose] public section
noncomputable section

open NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch.Paint

variable {D : Script} {M N : Paint D}

/-- Approximation at infinity in a specified denominator. -/
structure Ticket (M : Paint D) (q : Nat.Primes) (w a : ℝ) (f : D.R) : Prop where
  rate : Rate M 0
  pure : f.Pure
  int : (D.pow q a * f).Integral
  error : Rate (M - wet D f) (-w)
  margin : 0 ≤ w
  depth : 0 ≤ a

lemma exists_ticket [IsTotallyComplex D.K] (q : Nat.Primes) {w : ℝ} (hw : 0 ≤ w)
    (h : Rate M 0) : ∃ f, Ticket M q w w f := by
  obtain ⟨f,p,i,r⟩ := fill (wet D (D.pow q w) * M)
  refine ⟨_, h, (Op.pure_qpow D.n q (-w)).mul p, ?_, ?_, hw, hw⟩
  · rwa [Op.qpow_left_neg']
  · have := (rate_pow D q (-w)).mul r
    rw [mul_sub, ← mul_assoc, ← wet_mul D (Op.pure_qpow ..) (Op.pure_qpow ..),
      Op.qpow_neg_mul, wet_one, one_mul, ← wet_mul D (Op.pure_qpow ..) p, add_zero] at this
    exact this

namespace Ticket

variable {q : Nat.Primes} {w a b : ℝ} {f g : D.R}

lemma wet_rate (h : Ticket M q w a f) : Rate (wet D f) 0 := by
  simpa using h.rate.sub (h.error.mono (neg_nonpos.mpr h.margin))


lemma cost_of (h : Ticket M q w a f) (r : Rate (wet D f) b) (hn : 0 ≤ a + b) :
    (D.pow q a * f).Good D.n ∧ (D.pow q a * f).cost D.n ≤ a + b := by
  refine Rate.good ((Op.pure_qpow ..).mul h.pure) h.int hn ?_
  rw [wet_mul D (Op.pure_qpow ..) h.pure]
  exact (rate_pow D q a).mul r

lemma cost (h : Ticket M q w a f) :
    (D.pow q a * f).Good D.n ∧ (D.pow q a * f).cost D.n ≤ a := by
  simpa using h.cost_of h.wet_rate (by simpa using h.depth)

lemma cost_of_zero (h : Ticket 0 q w a f) (hle : w ≤ a) :
    (D.pow q a * f).cost D.n ≤ a - w :=
  (h.cost_of (by simpa using h.error.neg) (sub_nonneg.mpr hle)).2

lemma rat (h : Ticket M q w a f) : f.Rat D.n := by
  simpa only [Op.qpow_left_neg] using (Op.rat_qpow _ q (-a)).mul h.cost.1.rat

lemma pad (h : Ticket M q w a f) (hle : a ≤ b) : Ticket M q w b f :=
  { h with
    depth := h.depth.trans hle
    int := by rw [← sub_add_cancel b a, Script.pow, Op.qpow_add, mul_assoc]
              exact (Op.integral_qpow _ q (sub_nonneg.mpr hle)).mul h.int }

lemma tiny (hw : 0 ≤ w) (ha : 0 ≤ a) (h : Rate M (-w)) : Ticket M q w a 0 :=
  ⟨h.mono (neg_nonpos.mpr hw), Op.pure_zero, by simp, by simpa, hw, ha⟩


lemma add (h : Ticket M q w a f) (k : Ticket N q w a g) : Ticket (M+N) q w a (f+g) :=
  ⟨h.rate.add k.rate, h.pure.add k.pure, by rw [mul_add]; exact h.int.add k.int,
    by rw [wet_add, add_sub_add_comm]; exact h.error.add k.error, h.margin, h.depth⟩

lemma neg (h : Ticket M q w a f) : Ticket (-M) q w a (-f) :=
  ⟨h.rate.neg,h.pure.neg,by rw [mul_neg]; exact h.int.neg,
    by rw [wet_neg, ← neg_sub']; exact h.error.neg, h.margin,h.depth⟩

lemma sub (h : Ticket M q w a f) (k : Ticket N q w a g) : Ticket (M-N) q w a (f-g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Ticket M q w a f) (k : Ticket N q w b g) : Ticket (M*N) q w (a+b) (f*g) := by
  refine ⟨by simpa using h.rate.mul k.rate, h.pure.mul k.pure, ?_, ?_,
    h.margin, add_nonneg h.depth k.depth⟩
  · rw [Script.pow, Op.qpow_add, mul_assoc, (Op.qpow_commute ..).left_comm g, ← mul_assoc]
    exact h.int.mul k.int
  · rw [wet_mul D h.pure k.pure, ← sub_add_sub_cancel _ (wet D f * N), ← sub_mul, ← mul_sub]
    exact Rate.add (by simpa using h.error.mul k.rate) (by simpa using h.wet_rate.mul k.error)

/-- Integral operator dividing out its movement. -/
lemma slow (hw : 0 ≤ w) (h : f.Good D.n) (hp : f.Pure) (hc : f.cost D.n ≤ a) :
    Ticket (wet D (D.pow q (-a) * f)) q w a (D.pow q (-a) * f) := by
  refine ⟨?_,(Op.pure_qpow ..).mul hp, ?_, by rw [sub_self]; exact Rate.zero, hw,
    h.cost_nonneg.trans hc⟩
  · rw [wet_mul D (Op.pure_qpow ..) hp]
    simpa using (rate_pow D q (-a)).mul ((rate_of_good D h).mono hc)
  · rw [Op.qpow_left_neg']; exact h.integral

end Ticket
end OAI.NumberTheory.ShaFiniteness.Arch.Paint
