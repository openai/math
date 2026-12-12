module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Diamond
public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Distance
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps

/-!
# Vertical propagation

We have a square of plates on the full bus, each row an edge for
which highBits is exact. Columns are fast, and after highBits admissiblePair.
Then activity and positivity propagate from the second row to
the first.

For the shear move the high bits in the two rows are again
admissiblePair. Displacement agreement transfers activity. For positivity
use the EllipticTest disk lemma to compare a disk on the second
component to a prescribed one on the first.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

local notation "Ω" => UltraGerm M.U ℂ

open Return Schanuel.BackwardExtension

/-- Hypotheses on a horizontal edge for vertical propagation. -/
structure Edge (m : ι → ℕ) (a x : FullRegister M Unit) : Prop where
  lower : FullRegister.Tight a
  upper : FullRegister.Tight x
  base : Maxwell M a
  peak : Maxwell M x
  le : a ≤ x
  keeps :
    length (highBits m x) - length (highBits m a) = length x - length a

variable {m : ι → ℕ} {a b x y : FullRegister M Unit}

namespace Edge

theorem between (e : Edge m a x) {z : Ω} (hz : M.K.log.Sub z) :
    graph a x z ∈ Set.Icc (pair a a) (pair x x) :=
  graph_between e.lower.band e.upper.band e.base e.peak e.le hz

omit [DigitScale.Facts] in
theorem keeps_pair (e : Edge m a x) (hm : m ≤ M.width) :
    length (highBits m (pair x x)) - length (highBits m (pair a a)) =
      length (pair x x) - length (pair a a) := by
  rw [highBits_pair hm, highBits_pair hm]
  simp only [length_pair]
  linear_combination 2 * e.keeps

theorem high_displacement (e : Edge m a x) (hm : m ≤ M.width)
    {z : Ω} (hz : M.K.log.Sub z) :
    D (highBits m (graph a x z)) (highBits m (graph a x 0)) = active a x z := by
  refine ((discContraction_highBits hm).D_eq (e.keeps_pair hm)
    (e.between hz) (e.between M.K.log.good_zero)).trans ?_
  rw [graph_zero e.lower.band e.upper.band, D_graph_pair e.lower.band e.upper.band hz]

end Edge

section

variable [∀ i, (M.arena i).Buffered] {s : RotationTree ι GaussianGL → Prop}

/-- Hypotheses on two rows. High oil only needed at left endpoint. -/
structure Square (s : RotationTree ι GaussianGL → Prop) (m : ι → ℕ)
    (a x b y : FullRegister M Unit) : Prop where
  first : Edge m a x
  second : Edge m b y
  fast_left : MetricFixed s (pair a b)
  fast_right : MetricFixed s (pair x y)
  admissiblePair : AdmissiblePair s (highBits m a) (highBits m b)

namespace Square

variable (g : Square s m a x b y)
variable [Return.Facts] (hs : Modest M s)

include g hs in
theorem graph_fast {z : Ω} (hz : M.K.log.Sub z) :
    MetricFixed s (pair (graph a x z) (graph b y z)) :=
  (stage M).fast_push hs (gl_rise hz)
    (FullRegister.padded_pair.mpr ⟨g.first.lower.padded, g.first.upper.padded⟩)
    (FullRegister.padded_pair.mpr ⟨g.second.lower.padded, g.second.upper.padded⟩)
    ((projectionLaws M).fast_pair g.fast_left g.fast_right)

variable (hm : m ≤ M.width)

omit [DigitScale.Facts] in
include g hm in
theorem pair_admissiblePair : AdmissiblePair s (highBits m (pair a a)) (highBits m (pair b b)) := by
  rw [highBits_pair hm, highBits_pair hm]
  exact g.admissiblePair.pair g.admissiblePair

include hs hm g in
/-- Horizontal GL makes the pair fast. Hence at high bits it is firm, hence admissiblePair. -/
theorem high_oiled {z : Ω} (hz : M.K.log.Sub z) :
    AdmissiblePair s (highBits m (graph a x z)) (highBits m (graph b y z)) := by
  have base := g.pair_admissiblePair hm
  have l₁ := highBits_mono hm (g.first.between hz).1
  have l₂ := highBits_mono hm (g.second.between hz).1
  have b₁ := band_graph g.first.lower.band g.first.upper.band z
  have b₂ := band_graph g.second.lower.band g.second.upper.band z
  exact base.above hm (g.graph_fast hs hz) b₁ b₂ l₁ l₂

include hs hm g in
/-- Vertical propagation of activity. -/
theorem active_eq (bal : Balance M s) {z : Ω} (hz : M.K.log.Sub z) :
    active a x z = active b y z := by
  rw [← g.first.high_displacement hm hz, ← g.second.high_displacement hm hz]
  exact bal.match_D (g.high_oiled hs hm hz) (g.high_oiled hs hm M.K.log.good_zero)

end Square

section
variable (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s)

omit [DigitScale.Facts] in
include hc hl hf in
/-- Across an admissiblePair relation, a hasContinuousRep family above a admissibleState point makes
a disc if its partner family does. -/
theorem disc_vertical {α : Type} [Finite α]
    {u v : (ι → ClosedUnitDisc) → Register M.toScaledFamily m α}
    (hu : HasContinuousRep u) (hv : Disc v)
    (h : ∀ z, AdmissiblePair s (u z) (v z))
    {l : Register M.toScaledFamily m α} (base : AdmissibleState l) (hb : ∀ z, l ≤ u z) :
    Disc u := by
  have d := hu.disc_discExtension
  refine d.congr fun z => ?_
  have b := d.lower_of_rim (fun ζ => (hb _).trans_eq (hu.discExtension_rim ζ).symm) z
  have s₁ : EllipticTest s (discExtension u z) (v z) := by
    apply EllipticTest.disc d hv
    · intro ζ
      rw [hu.discExtension_rim]
      exact (h _).fast
    · intro ζ
      rw [hu.discExtension_rim]
      exact (h _).left.finance
    · exact fun ζ => (h _).right.finance
  have s₂ := EllipticTest.of_fast (h z).fast (h z).left.finance (h z).right.finance
  have right := (h z).right.here
  exact (s₁.inj s₂ hc hl hf (base.above b (d.band z).upper).here right (h z).left.here right).mpr rfl

end

namespace Square

variable (g : Square s m a x b y) [Return.Facts] (hs : Modest M s) (hm : m ≤ M.width)
variable (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s)
include hc hl hf g hs hm

theorem disc {z : (ι → ClosedUnitDisc) → Ω}
    (hz : ∀ w, M.K.log.Sub (z w))
    (u : HasContinuousRep (fun w => graph a x (z w)))
    (v : Disc (fun w => graph b y (z w))) :
    Disc (fun w => graph a x (z w)) := by
  apply ((discContraction_highBits hm).disc_iff (g.first.keeps_pair hm) u (fun w => g.first.between (hz w))).mp
  exact disc_vertical hc hl hf (u.highBits hm)
    ((discContraction_highBits hm).disc (g.second.keeps_pair hm) v (fun w => g.second.between (hz w)))
    (fun w => g.high_oiled hs hm (hz w)) (g.pair_admissiblePair hm).left
    (fun w => highBits_mono hm (g.first.between (hz w)).1)

/-- Vertical propagation of positive sign. -/
theorem pos (p : Pos b y) : Pos a x := by
  intro f hd hw
  exact g.disc hs hm hc hl hf (small_slope M hw)
    (clouded_graph g.first.lower.band g.first.upper.band f (fun i => (hd i).continuousOn_ball))
    (p f hd hw)

/-- Vertical propagation of negative sign. -/
theorem minus (p : Minus b y) : Minus a x := by
  intro f hd hw
  exact g.disc hs hm hc hl hf (small_star_slope M hw)
    (clouded_graph g.first.lower.band g.first.upper.band (fun i z => star (f i z))
      (fun i => (hd i).continuousOn_ball.star)) (p f hd hw)

end Square

end

end OAI.NumberTheory.Transcendence.Schanuel.Signs
