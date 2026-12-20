module
public import OAI.NumberTheory.ShaAV.Seed.SpanConfig
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaAV.Seed.SecBasic
import OAI.NumberTheory.ShaAV.Seed.SpanField
import OAI.NumberTheory.ShaAV.Seed.SpanPair
import OAI.NumberTheory.ShaAV.Seed.SpanTrace
import OAI.NumberTheory.ShaAV.Metric.Scale

/-!
# The moving argument

We move a tight section by a conjugation fixing the mark difference.
This involves a compensated translation, with controls:

* The displacement has bounded height.
* The metric bounds are multiplicative across the parallelogram
  pairing.
* One scalar per moved section takes care of weights at the
  displacement.
* The resulting section can be recovered from tight sections over K
  by trace descent.

Both scaling and tracing happen over a field of controlled cost, and
the total additional cost is only linear.

Compare `ShaFiniteness.Seed.Move`, which moves sections similarly in
the elliptic setting.
-/

public section

namespace SAV.Span

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module

private lemma cheap [PlainAPI] (X : AV) [X.Standard] [X.Algebraic] :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ K, X.Defined K → ∀ (d : ℕ) (x : X),
      ∃ b, X.SmallSec 1 d X.act K (P * d) b ∧ b x ≠ 0 := by
  obtain ⟨P,hP,h⟩ := PlainAPI.plain X
  refine ⟨P,hP.le,fun K hK d x => ?_⟩
  by_contra! bad
  have hz : X.sec 1 d ≤ LinearMap.ker (LinearMap.proj x) := by
    rw [← h K hK]
    exact Submodule.span_le.mpr bad
  rw [X.sec_one] at hz
  have hm : X.var (X.lead x) ^ d ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  exact pow_ne_zero d (show X.coord x (X.lead x) ≠ 0 by simp) (hz hm)

namespace Config

variable [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic] {F : Amb}
  {hF : X.Defined F} {c : Config hF}

private lemma paired {d : ℕ} {A B R : ℝ} {f b : X → ℂ} {z : ℂ}
    (g : fixer F) (hτ : X.act g.val c.τ = c.τ)
    (hf : c.Tight c.K d A f)
    (hb : X.SmallSec 1 d X.act (c.field g) B b)
    (hz : z ∈ c.field g)
    (hz' : ∀ w : World, w.v z ≤ exp (winf R w) * X.weight w (c.shift g) ^ (2*d)) :
    c.Tight (c.field g) (2*d) (R + (A + B))
      (pairMove d (c.shift g) z (X.gal g.val f) b) := by
  obtain ⟨hbound,htube⟩ := hf.gal_bound g hτ
  refine ⟨⟨pair_mem ?_ hb.mem,
    pair_cov (c.defined g) (c.rat_shift g) hz (c.gal_cov g hf.1.cov) hb.cov, ?_⟩, ?_⟩
  · rw [X.sec_one]
    exact (hF g.property).gal_mem (by rw [← X.sec_one]; exact hf.1.mem)
  · intro w x
    apply le_trans (fee_pair_le (exp_pos _).le (hz' w) (hbound w _) (hb.bound w _))
    rw [← exp_add, ← exp_add]
    cases w <;> simp [winf, wbase]
  · intro e x hx
    apply le_trans (fee_pair_le (exp_pos _).le (hz' _) (htube e x hx) (hb.fin e _))
    rw [show winf R (.fin e) = 0 from rfl, exp_zero, one_mul, mul_one]

variable [NumberField F] [Pads]

/-- With a linear overhead one can move the section up to extra
factors avoiding any desired point. -/
lemma move [PlainAPI] (hF : X.Defined F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Config hF) {d : ℕ} {A : ℝ} {f : X → ℂ},
      d ≤ c.L → c.Tight c.K d A f →
      ∀ g : fixer F, X.act g.val c.τ = c.τ →
      ∀ x, f (c.back g x) ≠ 0 →
        ∃ a ∈ c.tightSpan (2*d) (A + C * c.L),
          a x ≠ 0 ∧ ∀ y, f (c.back g y) = 0 → a y = 0 := by
  obtain ⟨P,hP,plain⟩ := cheap X
  have := X.scaleFee_nonneg
  -- In units of L, allow:
  -- scaling 4 + 8 + scaleFee; auxiliary section P; trace 4 + 4 + 1.
  refine ⟨21 + X.scaleFee + P, by positivity, ?_⟩
  intro c d A f hd hf g hτ x hx
  obtain ⟨b,hb,hbx⟩ := plain _ (c.defined g) d (x - c.shift g)
  obtain ⟨z,hz,hzne,hz'⟩ := X.exists_scale (c.defined g) (c.rat_shift g) (2*d)
  refine ⟨_, (paired g hτ hf hb hz hz').descend (c.le_field g) ?_, ?_, ?_⟩
  · obtain ⟨had,hlog⟩ := c.field_cost g
    have hd' : (d : ℝ) ≤ c.L := by exact_mod_cast hd
    have hL : (1 : ℝ) ≤ c.L := by exact_mod_cast c.Lpos
    push_cast
    linarith only [had,hlog,hd',hL,
      mul_le_mul_of_nonneg_left hd' hP, le_mul_of_one_le_right this hL,
      mul_le_mul_of_nonneg_left (c.shift_height g) (Nat.cast_nonneg (α := ℝ) d)]
  · rw [pair_ne hzne, gal_back]
    exact ⟨(map_ne_zero _).mpr hx,hbx⟩
  · intro y hy
    rw [pairMove, gal_back, hy, map_zero, zero_mul, mul_zero, mul_zero]

end Config
end SAV.Span
