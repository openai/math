module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof.Slots
public import OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof.Capacity
import OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof.Intervals
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.InverseBuild
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Reducing venue laws to kernel capacities

We exploit two interval optimizations on primal scalar tapes:
translation scaling on both intervals, and capacity comparison between
tapes on the lower interval. We use this to get:
* translation of both broad tilt profiles on emitter tapes;
* degree and tilt of broad codas independent of emitter tape at
  unit multiplier (indeed scaling linearly with multiplier);
* cheapness parameter valid uniformly (width-affinity gives it
  away from broad too), and combined with `slots`, UI.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof

open ArithmeticIntersections Arith
open scoped Ac

section Turn

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}
  {A : ETape P L} {r : Reversal R S}

private lemma prepared (h : A.Turns r Q) : Prepared (A.rev r Q) :=
  ⟨h.valid, rfl⟩

variable [Coherent R] [Coherent S] (r Q) {X : Box L} {w : ℝ}

private lemma lo_rev (h : A.Valid) (hw : X.mass < w) (t : ℝ) :
    lo (A.rev r Q) w X t =
    (h.coda hw).degree.profit t + (t * (h.coda hw).rank - (h.coda hw).deg) :=
  lower _ _ _ r (h.coda_short hw) t

private lemma hi_rev (h : A.Valid) (hw : X.mass < w) (t : ℝ) :
    hi (A.rev r Q) w X t =
    ↑((A.S X w).degree.profit t + (t * (A.T w).rank - (A.T w).deg)) :=
  upper _ _ r (h.ev_sat hw) t

end Turn

variable {b : Base} {L : ℝ} {A B : ETape b.P L}

private lemma coda_size (h : A.Valid) {X : Box L} {w} (hw : X.mass < w) :
    (h.coda hw).rank = A.mult * (w - X.mass) ∧
      (A.S X w).deg = -(h.coda hw).deg := by
  have ses : ∃ i p, (A.S X w).SES (A.T w) (h.coda hw) i p :=
    ⟨_,_,_,_,rfl,rfl,h.coda_short hw⟩
  obtain ⟨i,p,k⟩ := ses
  have hw' := X.mass_pos.le.trans hw.le
  constructor
  · have e := k.rank
    rw [h.rank hw', h.rankS] at e
    linarith
  · linarith [k.deg, (h.neutral hw').deg]

variable [ReversalAPI] [ETape.ReversalAPI] [PNT.PrimeTheorem]
  [HaveTapeSource]
  [KernelAPI] [HaveTiltTrick]

lemma coda_compare [b.Valid] (hA : A.Valid) (hB : B.Valid) (ha : A.mult = 1)
    {X : Box L} {w} (hw : X.mass < w) :
    (hB.coda hw).deg = B.mult * (hA.coda hw).deg ∧
    ∀ t, (hB.coda hw).tiltSup [] t = (B.mult : EReal) * (hA.coda hw).tiltSup [] t := by
  obtain ⟨S,⟨r⟩⟩ := exists_reversal b.R
  have := r.full
  have := r.ambient
  obtain ⟨Q,hQ,refl⟩ := Slot.places r hA.places
  have eq := Prepared.compare (prepared (hA.turns hQ refl))
    (prepared (hB.turns hQ refl)) ha X (X.mass_pos.le.trans hw.le)
  have rr : 1 * (hB.coda hw).rank = B.mult * (hA.coda hw).rank := by
    rw [(coda_size _ _).1, (coda_size _ _).1, ha, one_mul, one_mul]
  simp only [lo_rev _ _ hA hw, lo_rev _ _ hB hw] at eq
  simpa only [one_mul] using remove_affine (hA.coda hw) (hB.coda hw)
    (d₁ := (hA.coda hw).deg) (d₂ := (hB.coda hw).deg)
    one_pos rr (fun t => by rw [one_mul]; exact eq t)

private lemma shift [OptimizationAPI] [b.Valid] (h : A.Valid) (d : ℝ) (X : Box L) (w : ℝ)
    (h₀ : X.mass < w) (h₁ : (X.shift d).mass < w) (x : ℝ) :
    ((A.S (X.shift d) w).tiltSup [] (Real.exp d * x) =
      (Real.exp d : EReal) * (A.S X w).tiltSup [] x) ∧
    ((h.coda h₁).tiltSup [] (Real.exp d * x) =
      (Real.exp d : EReal) * (h.coda h₀).tiltSup [] x) := by
  obtain ⟨S,⟨r⟩⟩ := exists_reversal b.R
  have := r.full
  have := r.ambient
  obtain ⟨Q,hQ,refl⟩ := Slot.places r h.places
  have eq := Prepared.move (prepared (h.turns hQ refl)) X (X.mass_pos.le.trans h₀.le) d
  simp only [hi_rev _ _ h h₁, hi_rev _ _ h h₀, lo_rev _ _ h h₁, lo_rev _ _ h h₀,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff] at eq
  constructor
  · exact (remove_affine _ _ (Real.exp_pos d) rfl (fun t => (eq t).2)).2 x
  · have rr : (h.coda h₁).rank = (h.coda h₀).rank := by
      rw [(coda_size _ _).1, (coda_size _ _).1]
      simp [Box.mass, Box.shift]
    exact (remove_affine _ _ (Real.exp_pos d)
      (congrArg (Real.exp d * ·) rr) (fun t => (eq t).1)).2 x

variable [ETape.StructureAPI]

lemma slot_deg [b.Valid] (hA : A.Valid) (hB : B.Valid) (ha : A.mult = 1)
    (X : Box L) (w : ℝ) :
    (B.S X w).deg = B.mult * (A.S X w).deg := by
  obtain ⟨u,hu⟩ := exists_gt X.mass
  have h := (hA.structured.runsAt_deg X).diff w u
  have k := (hB.structured.runsAt_deg X).diff w u
  rw [(coda_size hA hu).2, ha] at h
  rw [(coda_size hB hu).2, (coda_compare hA hB ha hu).1] at k
  linarith [congrArg (B.mult * ·) h]

private lemma price {f : Fixture L} (v : Venue f) {T : ETape v.B.P L}
    (h : T.Valid) : T.Cheap f.a.price := by
  obtain ⟨t,k⟩ := v.anchor
  intro X w
  have g := k.cheap X w
  rw [k.one, one_mul] at g
  rw [slot_deg k.valid h k.one, ← mul_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left g h.mult_pos.le

theorem venueAPI [OptimizationAPI] [DeviationAPI] [ETape.DepthAPI] [Slot.SystemAPI] : VenueAPI where
  shift _ _ _ _ h d X w h₀ h₁ x := shift h d X w h₀ h₁ x
  price f := ⟨f.a.price, fun v _ h => price v h⟩
  smooth {_ f _} _ _ v T hT ht := by
    choose A hA using (fun i => (v i).anchor)
    refine ⟨hT,ht,⟨f.a.price, fun i => price (v i) (hT i)⟩,
      slots hT ht (fun i => (hA i).valid) (fun i => (hA i).one) ?_, ?_⟩
    · intro X _
      obtain ⟨w,hw⟩ := exists_gt X.mass
      refine ⟨w, ui_fixed_tilt X.mass (f.a.slot X w hw) ?_
        (fun i => (hA i).slot hw)⟩
      intro i
      rw [(hA i).valid.rankS, (hA i).one, one_mul]
    · intro X w hw
      refine ui_fixed_tilt (w - X.mass) (f.a.coda X w hw)
        (fun i => by rw [(coda_size _ hw).1, ht, one_mul]) ?_
      intro i t
      rw [(coda_compare (hA i).valid (hT i) (hA i).one hw).2, ht, EReal.coe_one,
        one_mul, (hA i).coda]

end OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof
