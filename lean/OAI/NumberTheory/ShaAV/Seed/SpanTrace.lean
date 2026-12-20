module

public import OAI.NumberTheory.ShaAV.Seed.SpanTube
import OAI.NumberTheory.ShaAV.Seed.Trace

/-!
# Relative trace of a tight section

The weight in the trace argument includes the bonus demanded on our two
tubes. It suffices to check preservation of the smallness conditions by
every conjugation over K.
-/

public section
noncomputable section

namespace SAV.Span.Config

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module

variable [NNData] {X : AV} {F : Amb} {hF : X.Defined F} (c : Config hF)

open Classical in
private def weight (d : ℕ) (w : World) (x : X) : ℝ :=
  if ∃ e, w = .fin e ∧ c.InTube e x
  then X.meter 1 d w x / c.target
  else X.meter 1 d w x

variable {d : ℕ} {B : ℝ} {f : X → ℂ}

private lemma weight_iff :
    SmallW (c.weight d) B f ↔
      (∀ w x, X.fee 1 d w f x ≤ exp (winf B w)) ∧
      ∀ e x, c.InTube e x → X.fee 1 d (.fin e) f x ≤ c.target := by
  have iff' (e) (x) :
      ((World.fin e).v (f x) * (X.meter 1 d (.fin e) x / c.target) ≤
        exp (winf B (.fin e))) ↔
      X.fee 1 d (.fin (e : Pad c.p)) f x ≤ c.target := by
    rw [← mul_div_assoc, div_le_iff₀ c.target_pos, show winf B (.fin e) = 0 from rfl,
      exp_zero, one_mul, AV.fee]
  constructor
  · intro h
    have tube e x (hx : c.InTube e x) : X.fee 1 d (.fin e) f x ≤ c.target := by
      have := h (.fin e) x
      rw [weight, if_pos ⟨_,rfl,hx⟩] at this
      exact (iff' e x).mp this
    refine ⟨?_,tube⟩
    intro w x
    by_cases hx : ∃ e, w = .fin e ∧ c.InTube e x
    · obtain ⟨e,rfl,hx⟩ := hx
      exact ((tube e x hx).trans c.target_le).trans_eq exp_zero.symm
    · have := h w x
      rw [weight, if_neg hx] at this
      exact this
  · rintro ⟨h,tube⟩ w x
    unfold weight
    split
    · rename_i hx
      obtain ⟨e,rfl,hx⟩ := hx
      exact (iff' e x).mpr (tube e x hx)
    · exact h w x

variable {c} [X.Standard] [X.Algebraic] [MetricKit]

lemma Tight.descend {E : Amb} [NumberField E] (hf : c.Tight E d B f)
    (hle : c.K ≤ E) {H : ℝ}
    (hb : log (finrank ℚ E) + (adelicCost E + 1 + B) ≤ H) :
    f ∈ c.tightSpan d H := by
  have hconj (a : AutC) (ha : Fixes a c.K) :
      X.gal a f ∈ X.sec 1 d ∧ SmallW (c.weight d) B (X.gal a f) := by
    constructor
    · rw [X.sec_one]
      exact (c.hK ha).gal_mem (by rw [← X.sec_one]; exact hf.1.mem)
    · let g : fixer F := ⟨a,ha.mono c.le⟩
      obtain ⟨hw,htube⟩ := hf.gal_bound g (c.τRat.act ha)
      refine c.weight_iff.mpr ⟨hw,fun e x hx => ?_⟩
      have := htube e x hx
      rw [c.shift_zero g ha, add_zero] at this
      exact this
  refine (Submodule.span_mono ?_ (mem_span_smallW_of_conj hle
    (fun _ _ hg hh => (c.hK hg).act_mul (c.hK hh)) hf.1.cov hconj hb) :
      f ∈ Submodule.span ℂ {b | c.Tight c.K d H b})
  rintro b ⟨hm,hcov,hw⟩
  obtain ⟨hw,ht⟩ := c.weight_iff.mp hw
  exact ⟨⟨hm,hcov,hw⟩,ht⟩

end SAV.Span.Config
