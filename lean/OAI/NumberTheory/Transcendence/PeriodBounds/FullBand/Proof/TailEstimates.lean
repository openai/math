module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Laws
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureStep
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross

/-!
# Steps from two-sided tails

*Arithmetic estimates* §E8, plus some consequences of the finite-band and pad
tail theory needed here.

 In particular the two-sided ribbon length estimate
even for grades is effectively already present (`StateSpace.Step.Crop.Tail`);
we use the exported bounds to retrieve it.
Existence from marker family as in `FullBand.Proof.Core` for step 0
(small adaptation / modified).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter LimitStates
open scoped Alphabet

namespace StateSpace.Toe

section
variable [Digit] [StateLaws] {I : Type} [Finite I]

lemma ribbon (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {J : DigitBand I} {x : A (Labels J)}, Arena.Caps t.l t.u x →
        ∀ {j}, J.Tails t a .low j x → J.Tails t a .high j x →
          |A.length x - A.length (J.step A t j)| ≤ K := by
  obtain ⟨K,h⟩ := DigitBand.tail_bounds (ι := I) w a
  refine ⟨K,?_⟩
  intro _ _ _ _ hw _ _ c j l r
  have p := (h hw c j).1 l
  have q := (h hw c j).2.1 r
  unfold DigitBand.len at p q
  exact abs_le.mpr ⟨by linarith only [q], by linarith only [p]⟩

local notation "lg" => Real.log Digit.val

lemma close_middle (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {x : StateSpace A t I} {j}, x.Both a j → (x.dial (-(j * lg))).Close b 1 := by
  obtain ⟨b,h⟩ := tails_close (ι := I) a 0
  refine ⟨b,?_⟩
  intro A _ _ t x j p
  simpa [Digit.log_tick_eq] using h (S := 1) (by simp) (by simp)
    (tails_tick p.low (-j)) (tails_tick p.high (-j))

variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

lemma of_close_middle (x : StateSpace A t I) (j : ℤ) {a}
    (h : (x.dial (-(j * lg))).Close a 1) : x.Both a j := by
  constructor
  · simpa [Digit.log_tick_eq, ← dial_add, dial_zero] using tails_tick (close_tails_zero h).1 j
  · simpa [Digit.log_tick_eq, ← dial_add, dial_zero] using tails_tick (close_tails_zero h).2 j

lemma slice_dial (x : StateSpace A t I) (s) (z) :
    (x.dial z).sliceLow s = (x.sliceLow s).dial z ∧
    (x.dial z).sliceHigh s = (x.sliceHigh s).dial z := by
  classical
  let := Fintype.ofFinite I
  have h : (dialMatrix I z).det ≠ 0 := by simp [dialMatrix]
  exact ⟨sliceLow_act s h x, sliceHigh_act s h x⟩

end

public theorem digitTailLaws_holds [StateLaws] [Arena.Facts] : DigitTailLaws where
  ticks_tails h z := by simpa [Digit.log_tick_eq] using tails_tick h z
  both_dial := by
    intro _ I _ w a
    obtain ⟨b,h⟩ := close_middle (I := I) a
    obtain ⟨c,g⟩ := dial_close (ι := I) w b (Real.log Digit.val)
    refine ⟨c,?_⟩
    intro A _ _ t hw x j p z
    have e : |z - Digit.index z * Real.log Digit.val| ≤ Real.log Digit.val * max 1 1 := by
      rw [max_self, mul_one, abs_of_nonneg (sub_nonneg.mpr (Digit.index_lower z))]
      linarith only [Digit.index_upper z]
    have r := g hw (h p) e
    apply of_close_middle
    rw [← dial_add] at r ⊢
    convert r using 2
    push_cast
    ring
  both_slice := by
    intro _ I _ w a
    obtain ⟨b,h⟩ := close_middle (I := I) a
    obtain ⟨c,g⟩ := slice_rate (ι := I) w b
    refine ⟨c,?_⟩
    intro A _ _ t hw x j p s
    have r := g hw s (h p)
    rw [(slice_dial ..).1, (slice_dial ..).2] at r
    exact ⟨of_close_middle _ _ r.1, of_close_middle _ _ r.2.1⟩
  both_grade := by
    intro _ I _ w a
    obtain ⟨K,h⟩ := ribbon (I := I) w a
    refine ⟨K,?_⟩
    intro A _ _ t hw x j p J
    let c := fun _ : I => j
    let d := J.cut c
    constructor
    · have r := h hw ((caps_restrict J x).gradeQ d.good) (j := j)
        (fun k hk => DigitBand.splits_gradeQ d (p.low J k hk))
        (fun k hk => DigitBand.splits_gradeQ d (p.high J k hk))
      rwa [DigitBand.step, DigitBand.steps_cold _ (DigitBand.vacant_cuts (le_refl c) J).2] at r
    · have r := h hw ((caps_restrict J x).gradeK d.good) (j := j)
        (fun k hk => DigitBand.splits_gradeK d (p.low J k hk))
        (fun k hk => DigitBand.splits_gradeK d (p.high J k hk))
      rwa [DigitBand.step, DigitBand.steps_hot _ (DigitBand.vacant_cuts (le_refl c) J).1] at r

lemma relax [Digit] {I : Type} [Finite I] {A : Arena} {t : Therm}
    {a b s j} {x : StateSpace A t I} (h : x.Tails a s j) (le : a ≤ b) :
    x.Tails b s j := by
  intro J k hk
  have p := h J k (le.1.trans hk)
  cases s <;> obtain ⟨y,hy⟩ := p <;> exact ⟨y,hy.trans (le.2 k)⟩

end StateSpace.Toe

namespace FullBand.Boot

open StateSpace.Toe

section

variable [StateLaws] [Core] [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {I : Type} [Finite I] {x y : FullBand B t I} {j k : α → ℤ}

lemma start (j) : ∃ x : FullBand B t I, x.StepAt j ∧ x.RMaxwell := by
  obtain ⟨a,_,h⟩ := StateSpace.marker_bounds t.width
  let u : BandFamily B t I := BandFamily.family (fun _ i => StateSpace.marker (B.arena i) t)
  have c i : (u i).Close (a.fan I) 1 :=
    StateSpace.close_reindex (StateSpace.close_pile fun _ => (h le_rfl).1) _
  let v := u.dial (fun i => j i * Real.log Digit.val)
  have m : v.RMaxwell := (BandFamily.RMaxwell.family
    (fun _ => Eventually.of_forall fun _ => StateSpace.rmaxwell_marker)).dial _
  have s := (maxwell_live (Eventually.of_forall fun i =>
    StateSpace.localized_dial _ ⟨_,c i⟩) m).shows
  refine ⟨_, ⟨_, a.fan I, s, Eventually.of_forall fun i => of_close_middle _ _ ?_⟩, v, s, m⟩
  simpa [← StateSpace.dial_add, StateSpace.dial_zero] using c i

lemma size (hx : x.StepAt j) :
    x.length = B.eval fun i => -(Nat.card I * t.width * j i * Real.log Digit.val) := by
  obtain ⟨u,a,s,h⟩ := hx
  obtain ⟨K,p⟩ := StateSpace.tail_bounds (ι := I) t.width a
  rw [← s.length]
  refine B.eval_eq_of_bound K ?_
  filter_upwards [h,s.live.localized] with i hi l
  have q := (p le_rfl (j := j i)).1 (StateSpace.tendsto_length l)
  rw [AmbientSpace.length_step] at q
  apply abs_le.mpr
  constructor <;> linarith only [q.1 hi.low, q.2 hi.high]

lemma high (hx : x.StepAt j) (hy : y.HasTail .high k) (le : ∀ᶠ i in B.U, k i ≤ j i) :
    x ≤ y := by
  suffices q : (x ⊓ y).StepAt j from inf_eq_left.mp
    (eq_of_length_le inf_le_left (by rw [size q, size hx]))
  obtain ⟨u,a,s,h⟩ := hx
  obtain ⟨v,b,p,r⟩ := hy
  obtain ⟨c,g⟩ := StateSpace.tail_estimates (ι := I) t.width (a+b)
  refine ⟨_,c,s.lowOut p,?_⟩
  filter_upwards [le,h,r] with i l m n
  have z := g le_rfl (j i) (u i) (v i)
  exact ⟨z.2.2.1 (.inl (relax m.low (a.add_left b))),
    z.2.1 (relax m.high (a.add_left b)) (relax (StateSpace.tails_high_mono n l) (a.add_right b))⟩

lemma low (hx : x.StepAt j) (hy : y.HasTail .low k) (le : ∀ᶠ i in B.U, j i ≤ k i) :
    y ≤ x := by
  suffices q : (x ⊔ y).StepAt j from sup_eq_left.mp
    (eq_of_length_le le_sup_left (by rw [size q, size hx])).symm
  obtain ⟨u,a,s,h⟩ := hx
  obtain ⟨v,b,p,r⟩ := hy
  obtain ⟨c,g⟩ := StateSpace.tail_estimates (ι := I) t.width (a+b)
  refine ⟨_,c,s.highOut p,?_⟩
  filter_upwards [le,h,r] with i l m n
  have z := g le_rfl (j i) (u i) (v i)
  exact ⟨z.2.2.2 (relax m.low (a.add_left b)) (relax (StateSpace.tails_low_mono n l) (a.add_right b)),
    z.1 (.inl (relax m.high (a.add_left b)))⟩

lemma size_restrict (hx : x.StepAt j) (J) :
    (x.restrict J).length =
      B.eval fun i => (B.arena i).length ((J i).step (B.arena i) t (j i)) := by
  obtain ⟨u,a,s,h⟩ := hx
  obtain ⟨K,p⟩ := ribbon (I := I) t.width a
  rw [← (s.restrict J).length_eq]
  exact B.eval_eq_of_bound K (h.mono fun _ hi =>
    p le_rfl (StateSpace.caps_restrict ..) (hi.low _) (hi.high _))

end

section

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
variable {I : Type} [Finite I]

def Pattern [Arena.Facts] (t : Therm) (J : α → DigitBand I) (j : α → ℤ)
    (z : Obj B (fun i => Labels (J i))) : Prop :=
  let e := fun i => ((J i).cut fun _ => j i).split
  (z.gradeQ e = Obj.anchor _ _ t.l ∧ z.gradeK e = Obj.anchor _ _ t.u)
    ∧ z.PureOn t.l t.u

variable [Core] [StateSpace.DigitTailLaws] [B.VanishingBatch]

lemma pattern (x : BandFamily B t I) {a j} (h : ∀ᶠ i in B.U, (x i).Both a (j i))
    (J) {z} (s : (x.restrict J).Shows z) (b : z.Band t.l t.u) :
    Pattern t J j z := by
  let e := fun i => ((J i).cut fun _ => j i).split
  have te : Tile e := fun _ => DigitBand.Parts.good _
  obtain ⟨K,p⟩ := StateSpace.both_grade (I := I) t.width a
  have lo : z.gradeQ e = Obj.anchor _ _ t.l := by
    refine (Obj.eq_of_length_le (b.gradeQ te).lower (le_of_eq ?_)).symm
    rw [← (s.gradeQ te).length_eq, ← (Raw.shows_anchor ..).length_eq]
    exact B.eval_eq_of_bound K (h.mono fun _ hi => (p le_rfl hi _).1)
  have hi : z.gradeK e = Obj.anchor _ _ t.u := by
    refine Obj.eq_of_length_le (b.gradeK te).upper (ge_of_eq ?_)
    rw [← (s.gradeK te).length_eq, ← (Raw.shows_anchor ..).length_eq]
    exact B.eval_eq_of_bound K (h.mono fun _ hi => (p le_rfl hi _).2)
  refine ⟨⟨lo,hi⟩, Obj.PureOn.of_grade te b ?_ ?_⟩
  · rw [lo]
    exact Obj.pureOn_cold t.le
  · rw [hi]
    exact Obj.pureOn_hot t.le

variable {x : FullBand B t I} {j : α → ℤ}

lemma on_restriction (hx : x.StepAt j) (J) :
    Pattern t J j (x.restrict J) := by
  obtain ⟨u,a,s,h⟩ := hx
  exact pattern u h _ (s.restrict J) (band_restrict ..)

lemma on_full (hx : x.StepAt j) (v) :
    Pattern (B := B.deepIn v) (I := I) t (fun p => radial p.2) (fun p => j p.1) (x.fullIn v) := by
  let : (B.deepIn v).VanishingBatch := by unfold Batch.deepIn; infer_instance
  obtain ⟨u,a,s,h⟩ := hx
  let J : α × ℕ → DigitBand I := fun p => radial p.2
  let w : BandFamily (B.deepIn v) t I := fun p => u p.1
  have e : w.restrict J = u.fullIn v := funext fun _ => rfl
  refine pattern w (a := a) ?_ J ?_ (fullIn_band x v)
  · exact (Inner.eventually_both _ _).mpr (h.mono fun _ hi => Eventually.of_forall fun _ => hi)
  · rw [e]
    exact s.fullIn v

variable [StateLaws]

lemma prof (hx : x.StepAt j) {θ} (hj : B.AtDigit j θ) : x.Profile θ := by
  intro J l u b
  refine ⟨(on_restriction hx _).2, ?_⟩
  change x.gain J = _
  have m : Monotone (algebraMap ℝ (Ht B.U)) := algebraMap_mono _
  rw [gain_step (size_restrict hx), b.coordHi, b.coordLo, (B.coord_eq j).mpr hj,
    ← m.map_min, ← m.map_max, ← map_sub, ← map_mul]

lemma rules : StepRules B t I where
  exists_stepAt := start
  le_high h _ _ := high h
  ge_low h _ _ := low h
  pure h u := (on_full h u).2
  length := size
  restrict_length := size_restrict
  restrict_pureOn h J := (on_restriction h J).2
  restrict_anchors h J := (on_restriction h J).1
  fullIn_anchors h u := (on_full h u).1
  profile h _ := prof h
  sliceLow h s := by
    obtain ⟨u,a,p,h⟩ := h
    obtain ⟨b,g⟩ := StateSpace.both_slice (I := I) t.width a
    exact ⟨_,b,p.sliceLow s,h.mono fun _ hi => (g le_rfl hi s).1⟩
  sliceHigh h s := by
    obtain ⟨u,a,p,h⟩ := h
    obtain ⟨b,g⟩ := StateSpace.both_slice (I := I) t.width a
    exact ⟨_,b,p.sliceHigh s,h.mono fun _ hi => (g le_rfl hi s).2⟩
  dial h z := by
    obtain ⟨u,a,p,h⟩ := h
    obtain ⟨b,g⟩ := StateSpace.both_dial (I := I) t.width a
    exact ⟨_,b,p.dial z,h.mono fun _ hi => g le_rfl hi _⟩

end

public theorem bandStepComparison_holds [Core] [StateLaws] [StateSpace.DigitTailLaws] : BandStepComparison where
  rules _ _ _ _ _ := rules

end FullBand.Boot
end OAI.NumberTheory.Transcendence.PeriodBounds
