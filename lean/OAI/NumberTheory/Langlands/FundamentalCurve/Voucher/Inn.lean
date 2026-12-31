module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Peaks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.TranslateLaw.TranslateSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic

/-! # A prepared stop -/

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
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}

structure Inn (_ : Passage U (fun _ => R) T) (_ : Kit l m)
    (_ : R.Place) (c : I → ℝ) where
  pad : Padding I m false
  tall : Tendsto (c + pad.c) U.f atTop
  peak : Peaks U.f pad.J (fun i => - pad.c i)

variable {A : I → m.H.Bundle}

lemma down_peaks (k : Kit l m) {z : I → ℝ} :
    Peaks U.f (fun i => (down m).bundle (A i)) z ↔ Peaks U.f A z := by
  let := k.horiz.coherent
  have r i : ((down m).bundle (A i)).rank = (A i).rank := (down m).rank_eq _
  have d i : ((down m).bundle (A i)).dAbs (z i) = (A i).dAbs (z i) :=
    k.horiz.strong.dAbs _ _
  exact ⟨fun h => ⟨h.rank.congr r,h.dAbs.congr d⟩, fun h =>
    ⟨h.rank.congr fun _ => (r _).symm,h.dAbs.congr fun _ => (d _).symm⟩⟩

lemma twist_peaks (k : Kit l m) {z : I → ℝ} (v : R.Place) (c : I → ℝ) :
    Peaks U.f (Post.bundles (fun i => m.twist false v (c i)) A) z ↔
      Peaks U.f A (fun i => z i - c i) := by
  have e : Post.bundles (fun i => m.twist false v (c i)) A =
      fun i => ((down m).bundle (A i)).shift v (c i / v.weight) :=
    funext fun i => m.D.twist_bundle ..
  rw [e, Peaks.shift_iff, down_peaks k]
  simp only [mul_div_cancel₀ _ v.weight_pos.ne']

namespace Inn

variable {v : R.Place} {c : I → ℝ}
variable (n : Inn a k v c)

def depot : Depot a k :=
  ⟨v,c + n.pad.c,n.tall⟩

abbrev stuff (A : I → m.H.Bundle) :=
  fun i => (A i).tensor (n.pad.J i)

abbrev input (A : I → m.H.Bundle) :=
  Post.bundles n.depot.ground (n.stuff A)

lemma adjust [DeviationAPI] {z : I → ℝ}
    (p : Peaks U.f (Post.bundles (fun i => m.twist false v (c i)) A) z) :
    Peaks U.f (n.input A) z := by
  let := k.compatible
  apply (twist_peaks k v (c + n.pad.c)).mpr
  simpa only [Pi.add_apply,← sub_eq_add_neg,sub_add_eq_sub_sub] using
    ((twist_peaks k v c).mp p).tensor n.peak

variable [T.Coherent]

private lemma valid_aux {Y : I → R.Bundle} (h : Peaks U.f Y (fun _ => 0)) :
    ∃ C : T.Bundle, C.Neutral ∧ C.rank = 1 ∧ Nonempty (Bridge a Y C) :=
  let b := a.bridge h.ui
  let f := h.firm b
  ⟨_,f.neutral,f.rank,⟨b⟩⟩

lemma valid : n.pad.Valid a v where
  twist := valid_aux ((twist_peaks k _ _).mpr (by simpa using n.peak))
  moved {z t} h := by
    let B i := (m.D.translate false (z i)).bundle (n.pad.J i)
    let x i := (z i).scale * n.pad.c i
    let := k.compatible
    have e : (fun i => (m.moved false v (n.pad.c i) (z i)).bundle (n.pad.J i)) =
        Post.bundles (fun i => m.twist false v (x i)) B :=
      funext fun _ => AddMap.seq_bundle ..
    rw [e]
    apply valid_aux
    rw [twist_peaks k]
    refine ⟨n.peak.rank.congr fun _ => (k.translate.rank ..).symm,?_⟩
    have hh := (TimeGroup.continuous_scale.continuousAt.tendsto.comp h).mul n.peak.dAbs
    rw [mul_zero] at hh
    refine hh.congr fun i => ?_
    change (z i).scale * (n.pad.J i).dAbs (-n.pad.c i) =
      (B i).dAbs (0 - (z i).scale * n.pad.c i)
    rw [zero_sub,← mul_neg]
    exact (k.translate.dAbs ..).symm

end Inn
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
variable {v : R.Place} {c : I → ℝ}
variable (n : Inn a k v c)

/-- Tickets available at an inn. -/
structure Inn.Ready (r : Ballot a F l m l' m') (A : I → m.H.Bundle) : Prop where
  issue {C : T.Bundle} (b : Bridge a (n.input A) C) {z} (h : C.Firm z) :
    ∃ x : n.depot.Ticket r b, x.flag.shift = z

/-- Simultaneous provisioning. -/
class BookingAPI : Prop where
  book
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.Ambient]
    {l : t.Label G} {m : PrimeMotion P G}
    {I : Type} {U : UFrame I}
    {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
    {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
    [U.CI] (k : Kit l m) (r : Ballot a F l m l' m')
    {κ : Type} [Countable κ]
    (v : R.Place) (c : I → ℝ) (X : κ → I → m.H.Bundle) :
    ∃ n : Inn a k v c, ∀ j, n.Ready r (X j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
