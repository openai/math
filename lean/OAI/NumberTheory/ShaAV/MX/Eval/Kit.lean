module

public import OAI.NumberTheory.ShaAV.MX.Eval.Packet
public import OAI.NumberTheory.ShaAV.MX.Eval.Budget
public import OAI.NumberTheory.ShaAV.MX.Path.Adm
public import OAI.NumberTheory.ShaAV.MX.Path.Axis

/-!
# Interface for coefficient estimates

Our interpolation columns are combinations of atoms. To control evaluation
matrices we separate two contributions: the costs of the linear combination
coefficients themselves, and the costs per atom. This module states the local
estimates for the latter contribution. The rate has a slack part (constant
depending on the geometry, exponential in the level) and a proximity budget
part (center-dependent, from dividing by the frame). It is charged per unit of
word length and per unit of Taylor degree (including probe degree).

See `Budget` for the rate, `Packet` for the evaluation matrices.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC
open MvPowerSeries hiding X

section

variable [NNData] (X : AV)

/-- Coefficient bounds, uniform in the center given only the budget. -/
def AtomBound (s : Slack) (t : X.Arc Unit) : Prop :=
  ∀ {K : OAI.NumberTheory.ShaFiniteness.Amb} {b}, Pole X K b →
    ∀ {l m n} {x : X} {w : World} {D}, Budget X b ((2 ^ l : ℕ) • x) w D →
    ∀ (a : Atom X l m n) d k,
      w.v (coeff k (coeff d
        (pathPacket X b l (m+n) (X.lift x + t) (atom X l m n a)))) ≤
        evalRate s l w D ^ (4 ^ l * m + n + d.degree + k.degree)

/-- Sufficient growth estimates at all levels.

The two Gauss fields are for localization at infinity: projective coordinates
remain controlled on a disc even as one varies the center and adds an increment.
These fields do not involve the pole costs.
-/
structure GrowthProps (s : Slack) : Prop where
  le : baseSlack X ≤ s
  atom : ∀ {t : X.Arc Unit}, (t = 0 ∨ ∃ a, t = X.param.axis a) → AtomBound X s t
  adm : ∀ {t : X.Arc Unit} {K : OAI.NumberTheory.ShaFiniteness.Amb}, t.base = 0 → t.Adm K →
    ∃ s', s ≤ s' ∧ AtomBound X s' t
  packet : ∀ (l : ℕ) (x : X) (w : World) {i}, X.Peak w x i → ∀ j,
    w.Gauss (fun _ => (s w ^ (l + 1))⁻¹)
      ((packetPoint X l x).aff i j) (w.loss 2)
  path : ∀ (l : ℕ) (x : X) (w : World) {t : X.Arc Unit},
    (t = 0 ∨ ∃ a, t = X.param.axis a) → ∀ {i}, X.Peak w x i → ∀ j,
    w.Gauss (fun _ => (s w ^ (l + 1))⁻¹)
      ((pathPoint X l (X.lift x + t)).aff i j) (w.loss 2)

/-- Single slack for all axis paths and ordinary points. -/
def evalSlack : Slack := Classical.epsilon (GrowthProps X)

end

class EvalKit [NNData] : Prop where
  growth (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g] : ∃ s, GrowthProps X s

variable [NNData] [EvalKit] (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]

lemma growthProps : GrowthProps X (evalSlack X) :=
  Classical.epsilon_spec (EvalKit.growth X)

lemma packetPoint_gauss (l : ℕ) (x : X) (w : World) {i} (hi : X.Peak w x i) (j) :
    w.Gauss (fun _ => (evalSlack X w ^ (l + 1))⁻¹)
      ((packetPoint X l x).aff i j) (w.loss 2) :=
  (growthProps X).packet l x w hi j

lemma pathPoint_gauss (l : ℕ) (x : X) (w : World)
    {t : X.Arc Unit} (ht : t = 0 ∨ ∃ a, t = X.param.axis a)
    {i} (hi : X.Peak w x i) (j) :
    w.Gauss (fun _ => (evalSlack X w ^ (l + 1))⁻¹)
      ((pathPoint X l (X.lift x + t)).aff i j) (w.loss 2) :=
  (growthProps X).path l x w ht hi j

variable [MetricKit]

lemma size_zero_eval (w : World) : X.size w 0 ≤ evalSlack X w :=
  (size_zero_le X w).trans ((slack_le_base X w).trans ((growthProps X).le w))

variable {X} {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ}

lemma Pole.size_zero (_h : Pole X K b) (w : World) :
    X.size w 0 ≤ evalSlack X w := size_zero_eval X w

lemma Pole.bound' (h : Pole X K b) (w : World) (i) :
    w.v (b i) ≤ evalSlack X w :=
  (h.bound_base w i).trans ((growthProps X).le w)

end SAV.MX
