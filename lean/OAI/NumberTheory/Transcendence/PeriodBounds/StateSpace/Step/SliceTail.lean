module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropFit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FiniteTail

/-!
# One-sided comparator estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Stop

variable [Digit] {ι : Type} [Finite ι]

lemma weaken {A : Arena} {t : Therm} {x : StateSpace A t ι} {a b : Bond} {p j}
    (h : x.Tails a p j) (le : a ≤ b) : x.Tails b p j :=
  fun B i hi => DigitBand.Parts.Splits.enlarge (h B i (le.1.trans hi)) (le.2 _)

variable [CoreFacts]

lemma pass {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
    {x : StateSpace A t ι} {z : (B : DigitBand ι) → A (Labels B)} {a : Bond} {p j}
    (hz : Tendsto (fun B => AmbientSpace.embed t (z B)) atTop (𝓝 x.val))
    (tails : ∀ B : DigitBand ι, B.Tails t a p j (z B)) : x.Tails a p j := by
  intro C i hi
  refine split_limsup (fun B ε he => ?_) C
  obtain ⟨D,h,d⟩ := ((eventually_ge_atTop B).and (Metric.tendsto_nhds.mp hz ε he)).exists
  exact ⟨D,h,z D, (dist_comm ..).trans_le d.le,
    DigitBand.Parts.Splits.enlarge (tails D i hi) (le_add_of_nonneg_right he.le)⟩

variable [DigitBand.FiniteTailFacts]

section
variable [ComparatorFacts]

lemma tail_estimates (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (j : ℤ) (x y : StateSpace A t ι),
      ((x.Tails a .high j ∨ y.Tails a .high j) → (x.highOut y).Tails b .high j) ∧
      (x.Tails a .high j → y.Tails a .high j → (x.lowOut y).Tails b .high j) ∧
      ((x.Tails a .low j ∨ y.Tails a .low j) → (x.lowOut y).Tails b .low j) ∧
      (x.Tails a .low j → y.Tails a .low j → (x.highOut y).Tails b .low j) := by
  obtain ⟨b,h⟩ := DigitBand.tail_estimates (ι := ι) w a
  refine ⟨b, ?_⟩
  intro A _ _ t hw j x y
  have g := fun B => h hw B j (caps_restrict B x) (caps_restrict B y)
  exact
    ⟨fun p => pass (tendsto_highOut x y) fun B => (g B).1 (p.imp (· B) (· B)),
     fun p q => pass (tendsto_lowOut x y) fun B => (g B).2.1 (p B) (q B),
     fun p => pass (tendsto_lowOut x y) fun B => (g B).2.2.1 (p.imp (· B) (· B)),
     fun p q => pass (tendsto_highOut x y) fun B => (g B).2.2.2 (p B) (q B)⟩

lemma clamp_bounds (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} (x : StateSpace A t ι) {l h : StateSpace A t ι}, l.Close a S → h.Close a S →
        ((x.highOut l).lowOut h).Close b S ∧
        ((l.highOut x).lowOut h).Close b S ∧
        (h.lowOut (x.highOut l)).Close b S ∧
        (h.lowOut (l.highOut x)).Close b S := by
  obtain ⟨b,r⟩ := tail_estimates (ι := ι) w a
  obtain ⟨c,e⟩ := tail_estimates (ι := ι) w (a+b)
  obtain ⟨d,k⟩ := tails_close (ι := ι) c (a.delay+1)
  refine ⟨d, ?_⟩
  intro A _ _ t hw S x l h hl hh
  -- as Bounds.both_tails, same threshold for both points
  let j := ⌈(a.delay:ℝ) * max 1 S⌉₊
  have hr : a.Ready S j := Nat.le_ceil _
  have jm : ((j:ℤ):ℝ) ≤ (a.delay+1)*max 1 S := by
    rw [Int.cast_natCast]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [le_max_left (1:ℝ) S])
  have jl : -((-(j:ℤ) : ℤ):ℝ) ≤ (a.delay+1)*max 1 S := by simpa using jm
  obtain ⟨v,u⟩ := close_tails hh hr
  have cut (y) (hy : Tails b .high j y) :
      Close d S (y.lowOut h) ∧ Close d S (h.lowOut y) := by
    have p := weaken v (a.add_left b)
    have q := weaken u (a.add_left b)
    have z := weaken hy (a.add_right b)
    exact ⟨k jl jm ((e hw _ y h).2.2.1 (.inr p)) ((e hw _ y h).2.1 z q),
      k jl jm ((e hw _ h y).2.2.1 (.inl p)) ((e hw _ h y).2.1 q z)⟩
  have t := (close_tails hl hr).2
  have A := cut _ ((r hw _ x l).1 (.inr t))
  have B := cut _ ((r hw _ l x).1 (.inl t))
  exact ⟨A.1, B.1, A.2, B.2⟩

end

variable [SliceFacts] [Arena.Facts]

lemma tail_estimates_slice (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (j : ℤ) (x : StateSpace A t ι) (s : t.Span),
      (x.Tails a .high j → (x.sliceHigh s).Tails b .high j) ∧
      (x.Tails a .low j → (x.sliceLow s).Tails b .low j) := by
  obtain ⟨b,h⟩ := DigitBand.tail_estimates (ι := ι) w a
  refine ⟨b, ?_⟩
  intro A _ _ t hw j x s
  have g := fun B => h hw B j (caps_restrict B x) (A.caps_anchor s.prop.1 s.prop.2)
  exact
    ⟨fun p => pass (tendsto_sliceHigh s x) fun B => (g B).1 (.inl (p B)),
     fun p => pass (tendsto_sliceLow s x) fun B => (g B).2.2.1 (.inl (p B))⟩

end Stop

theorem TailEstimateLaw.of_prerequisites [CoreFacts] [DigitBand.FiniteTailFacts]
    [ComparatorFacts] [SliceFacts] [Arena.Facts] : TailEstimateLaw where
  tail_estimates := Stop.tail_estimates
  tail_estimates_slice := Stop.tail_estimates_slice
  clamp_bounds := Stop.clamp_bounds

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
