module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Low
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small palette extensions; common agenda goal

To get `Trip` we want `Hydrated` even on some other palettes
(in `arid`, under `Sip`). Here we check that if we have `Hydrated`
for nonempty faces with `Short` colors across the lineup, we automatically
have `Trip` for all of these, as those other palettes are still in the regime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup

open ArithmeticIntersections Arith Supply FieldSetup Twilight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

private lemma large {p} (h : S.Strong p) : 3 ≤ Real.log p := by
  have bounds : 512 ≤ S.spanCost := by unfold spanCost; omega
  have two : 512 ≤ S.spanCost ^ 64 :=
    bounds.trans (by simpa using
      Nat.pow_le_pow_right (show 0 < S.spanCost by omega) (show 1 ≤ 64 by decide))
  have fin : 512 < (p : ℝ) := by exact_mod_cast two.trans_lt h
  rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < (p : ℝ))]
  calc
    Real.exp 3 = Real.exp 1 ^ 3 := by
      simp
    _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le
      Real.exp_one_lt_three.le _
    _ ≤ _ := by linarith

private lemma wiggle {Leg : Type} (c : ClockData Leg) (y : c.Color) (j) (b) :
    Real.log (c.wiggleScale y j b) ∈ Set.Icc (-1) 1 := by
  have pos := c.wiggleScale_pos y j b
  rw [Set.mem_Icc, ← Real.exp_le_exp, ← Real.exp_le_exp (x := Real.log _),
    Real.exp_log pos, Real.exp_neg]
  have e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) e
  simp only [one_div] at this
  have := c.slack_nonneg y j
  have := c.slack_lt y j
  constructor <;> unfold ClockData.wiggleScale <;> split <;> linarith

private lemma variant {Leg : Type} (c : ClockData Leg) {y : c.Color}
    (hy : ∀ i, y i ∈ Set.Ioo 0 (1 / 2))
    (P : ℝ) (hP : 3 ≤ P) (v : c.Variant) (i : c.Jump) :
    c.variantColor y v i ∈ Set.Icc shutter (shutter + P) := by
  have ⟨hl, hu⟩ := hy i
  have base : y i ∈ Set.Icc shutter (shutter + P) := by
    unfold shutter
    constructor <;> linarith
  rcases v with ⟨⟩ | (⟨j, b⟩ | v)
  · exact base
  · change c.wiggle y j b i ∈ _
    by_cases h : i = j
    · subst j
      rw [ClockData.wiggle_self]
      obtain ⟨lo, hi⟩ := wiggle c y i b
      unfold shutter
      constructor <;> linarith
    rwa [c.wiggle_of_ne _ _ _ h]
  · exact base

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S}
  {I : Type}

abbrev style (L : Lineup W I) (J : S.Leg → Bool) : Style S := ⟨L.a, J⟩

variable {L : Lineup W I} {J : S.Leg → Bool} {h j : Face}
    {X z : Col → S.clock.Color}

lemma Sip.nonempty (sip : L.Sip h X j z) : j.Nonempty := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := sip
  exact ⟨_, Finset.mem_insert_self _ _⟩

lemma Sip.short (sip : L.Sip h X j z) (d)
    (hx : (L.style J).Short (L.donor d).p h X) :
    (L.style J).Short (L.donor d).p j z := by
  obtain ⟨f, c, y, sub, _, _, _, hy, sy, _, same, fresh⟩ := sip
  have big := large (L.donor d).strong
  constructor
  · intro b _
    by_cases hb : b ∈ f
    · rw [same _ hb]
      exact hx.clear b (sub hb)
    · rw [fresh _ hb]
      refine ⟨sy, fun i k i' k' => ?_⟩
      change y ⟨.inl i,k⟩ - y ⟨.inl i',k'⟩ < _
      linarith [(hy ⟨.inl i,k⟩).2, (hy ⟨.inl i',k'⟩).1]
  · intro b _ i
    by_cases hb : b ∈ f
    · rw [same _ hb]
      exact hx.band b (sub hb) i
    · rw [fresh _ hb]
      exact variant _ hy _ big none i
  · intro b _ i v k
    by_cases hb : b ∈ f
    · rw [same _ hb]
      exact hx.aux b (sub hb) i v k
    · rw [fresh _ hb]
      exact variant _ hy _ big v _

variable [VelocityKit.{0}]

theorem trip_of_hydrated (L : Lineup W I) (J : S.Leg → Bool)
    (hall : ∀ (f : Face) z, f.Nonempty →
      (∀ d, (L.style J).Short (L.donor d).p f z) → L.Hydrated f z)
    {h : Face} {X} (ne : h.Nonempty) (hx : ∀ d, (L.style J).Short (L.donor d).p h X) :
    L.Trip h X where
  nonempty := ne
  colors d := (hx d).clear
  arid j z sip := hall j z sip.nonempty (fun d => sip.short d (hx d))
  hydrated := hall h X ne hx

/-- Style alignment through the roster. -/
abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Basin.Hot (L : Lineup W I) (J : S.Leg → Bool) :=
  ∀ d, (L.style J).Ready (L.donor d).l

open Solo in
/-- Common viable agenda. -/
def Knot (L : Lineup W I) (h : Face) (X : Col → S.clock.Color) : Prop :=
  ∃ a : Agenda L.seat.script, ∀ (d : I) (sched : Schedule S.clock) (offset : S.Leg → ℝ),
    (∀ i ∈ h, (L.t X d).sched.relative i - sched.relative i = S.clock.shift offset 0) →
    Pulp.Viable { ((L.pack h X).pulp d) with
      ask := ⟨a, (W.bg.fuel S).regulator sched⟩, sched, offset }

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
