module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Booth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic

/-! # Batches of raw certificates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I}
variable {k : Kit l m}

/-- A sequence of raw presentations, with chosen width origins. -/
structure Batch (I : Type) (k : Kit l m) where
  X : I → m.H.Bundle
  q : ∀ i, Cert k (X i)
  b : I → ℝ

namespace Batch

variable (B : Batch I k)

abbrev ground (i) := (down m).bundle (B.X i)

abbrev roll (w) (i) := (B.q i).paper (B.b i + w)

abbrev jet (w) (f) (i) := (J (B.b i + w) f).bundle (B.X i)

abbrev wall (A : Box L) (w) (i) := B.jet w A.profile i

/-- Hypotheses allowing a new tape to be built. Only require the
denominator error at the chosen width origin for the tape itself;
pad farther when planning to carry arrows. -/
structure Live (U : UFrame I) : Prop where
  tall : Tendsto B.b U.f atTop
  err : Tendsto (fun i => (B.q i).err (B.b i)) U.f (𝓝 0)
  peak : Peaks U.f B.ground (fun i => -B.b i)

namespace Live

variable {B}
variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}
variable (h : B.Live U)
include h

lemma wide (w) : ∀ᶠ i in U.f, 0 ≤ B.b i + w := by
  filter_upwards [h.tall.eventually (eventually_ge_atTop (-w))]
  exact fun _ hi => neg_le_iff_add_nonneg.mp hi

lemma rank : Tendsto (fun i => (B.X i).rank) U.f (𝓝 1) :=
  h.peak.rank.congr fun _ => (down m).rank_eq _

lemma error :
    Tendsto (fun i => (B.q i).here.M.dNeg (-B.b i)) U.f (𝓝 0) := by
  have t := h.err.add h.peak.dNeg
  rw [add_zero] at t
  exact squeeze_zero (fun i => Bundle.dNeg_nonneg ..) (fun i => (B.q i).top_negative _) t

lemma ground_plus (hw : 0 ≤ w) :
    Tendsto (fun i => (B.ground i).dPlus (-(B.b i + w))) U.f (𝓝 w) := by
  have t : Tendsto (fun i => (B.ground i).dNeg (-(B.b i + w))) U.f (𝓝 0) :=
    squeeze_zero (fun _ => Bundle.dNeg_nonneg ..)
      (fun _ => Bundle.dNeg_monotone _ (by linarith)) h.peak.dNeg
  have r := (t.add h.peak.deg_sub).add (h.peak.rank.const_mul w)
  rw [mul_one,add_zero,zero_add] at r
  refine r.congr fun i => ?_
  unfold Bundle.dNeg
  ring

lemma roll_peak (hw : 0 ≤ w) :
    Tendsto (fun i => (B.roll w i).rank) U.f (𝓝 w) := by
  have r := (h.ground_plus hw).sub h.err
  rw [sub_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' r (h.ground_plus hw)
  · filter_upwards [h.wide w] with i hi
    apply sub_le_comm.mp
    exact ((B.q i).paper_estimate hi).2.trans (Bundle.dNeg_monotone _ (by linarith))
  · filter_upwards [h.wide w] with i hi
    exact sub_nonneg.mp ((B.q i).paper_estimate hi).1

lemma roll_rank (w) :
    Tendsto (fun i => (B.roll w i).rank) U.f (𝓝 (max w 0)) := by
  rcases le_total 0 w with hw|hw
  · rw [max_eq_left hw]
    exact h.roll_peak hw
  rw [max_eq_right hw]
  apply squeeze_zero' (Eventually.of_forall fun _ => R.rank_nonneg _) _ h.peak.dPlus
  filter_upwards [h.wide w] with i hi
  exact (sub_nonneg.mp ((B.q i).paper_estimate hi).1).trans
    (Bundle.dPlus_antitone _ (by linarith))

lemma roll_neutral (w) : ∀ᶠ i in U.f, (B.roll w i).Neutral :=
  (h.wide w).mono fun i => (B.q i).neutral_paper

lemma roll_ui (w) : UI U (B.roll w) :=
  UI.of_neutral ⟨_,(h.roll_rank w).eventually (ge_mem_nhds (lt_add_one _))⟩ (h.roll_neutral w)

lemma jet_rank (hf : l.SlotOK 0 f) (w) :
    Tendsto (fun i => (B.jet w f i).rank) U.f (𝓝 f.mass) := by
  have t := h.rank.const_mul f.mass
  rw [mul_one] at t
  exact t.congr fun _ => ((k.facts (hf.all_width _)).rank _).symm

lemma jet_deg (hf : l.SlotOK 0 f) (w) :
    Tendsto (fun i => (B.jet w f i).deg) U.f (𝓝 (l.slots.slot w f).deg) := by
  have t := (h.peak.deg_sub.const_mul f.moment).add (h.rank.const_mul (l.slots.slot w f).deg)
  rw [mul_zero,mul_one,zero_add] at t
  refine t.congr fun i => ?_
  rw [k.prices.deg (hf.all_width _),
    show (B.ground i).rank = (B.X i).rank from (down m).rank_eq _,
    show (B.ground i).deg = m.H.deg (B.X i).obj from (down m).deg_eq _,
    (B.X i).rank_eq_rk]
  exact Eq.trans (by ring)
    ((k.facts (hf.all_width (B.b i + w))).affine (B.X i).obj).symm

lemma wall_rank (A : Box L) (w) :
    Tendsto (fun i => (B.wall A w i).rank) U.f (𝓝 A.mass) := by
  simpa only [Box.mass_profile] using h.jet_rank (k.box _ A) w

lemma wall_deg (A : Box L) (w) :
    Tendsto (fun i => (B.wall A w i).deg) U.f (𝓝 (t.S A w).deg) := by
  rw [show (t.S A w).deg = _ from R.deg_iso (k.slots.boxMap_iso A w).iso]
  exact h.jet_deg (k.box ..) w

end Live
end Batch
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
