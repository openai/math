module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateSequences
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Presentations

/-!
# MetricVelocity presentation

BoundedGenerator for cable input. Based on `BoundedGenerator.wire`. See
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound` and `Can` for prior
use of the pulse generator for products of wires; here
in the stricter resource accounting of `BoundedGenerator`.
Credits also as in `Syntax`, `Cable`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds

variable {ι : Type} {X : Reg ι} {b : Cable X}

namespace Cable.Format

variable {L : ℕ} {T : ℝ} {step : ι → ℝ}

@[implicit_reducible]
def pulse (h : b.Format L T) (m : ValuedScale ι) (hs : m.step = step) :
    BoundedGenerator m X.bulk X where
  gen i := Gen.pulse (b.layout step i)
  dim := cap_dim ..
  rad := (Cap.const (max T 0)).of_le fun i => by
    rw [div_le_iff₀ (m.eps_pos i), mul_comm]
    subst step
    exact ((h.mono (le_max_left _ _)).rad_le (le_max_right ..) m.step i (m.step_pos i).le).trans
      (mul_le_mul_of_nonneg_right (m.step_le i) (le_max_right ..))
  sites := (Cap.const _).of_le (b.sites_card_le _)
  field _ := .one

lemma good_pulse (h : b.Format L T) (m : ValuedScale ι) (hs : m.step = step) :
    (h.pulse m hs).scroll.Good :=
  (h.pulse m hs).good_scroll m.polyn_one (cap_dim _ X) (fun _ => .pulse _)

end Cable.Format

namespace EvaluationScale.Stage

variable {d : EvaluationScale ι} {M : ℕ}

abbrev pulse (h : d.Stage M b) (m : ValuedScale ι) (hs : m.step = d.step) : BoundedGenerator m X.bulk X :=
  h.format.pulse m hs

lemma gen_pulse (h : d.Stage M b) (m : ValuedScale ι) (hs : m.step = d.step) (i : ι) :
    (h.pulse m hs).gen i = Gen.pulse (b.layout d.step i) := rfl

lemma good_pulse (h : d.Stage M b) (m : ValuedScale ι) (hs : m.step = d.step) :
    (h.pulse m hs).scroll.Good := h.format.good_pulse m hs

lemma rad_le (h : d.Stage M b) (i : ι) (hs : 0 ≤ d.step i) :
    (b.modem d.step i).rad ≤ d.step i * (M * d.k) :=
  h.format.rad_le (mul_nonneg (Nat.cast_nonneg _) d.hk.le) _ _ hs

lemma sites_card_le (h : d.Stage M b) (i : ι) :
    (b.modem d.step i).sites.card ≤ 2 ^ M + 1 :=
  (b.sites_card_le _ _).trans (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide) h.depth) _)

end EvaluationScale.Stage

end OAI.NumberTheory.Transcendence.VolumeComparison
