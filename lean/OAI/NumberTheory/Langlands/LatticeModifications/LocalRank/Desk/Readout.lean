module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.JetRank
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.WindowOutput
import OAI.NumberTheory.Langlands.LatticeModifications.Convex

/-!
# Desk for reading pressure and its caps

To use where one has a (possibly varying) scalar book along each
evaluation path e. Deduce comparisons in every Reading from these,
even though joint requests are on arrays before choosing evaluation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter PressureRoots
open scoped Topology

variable {I : Type}

universe u

structure Desk (X : I → Type) (U : UFrame I) (Ω : Type) [MeasurableSpace Ω]
    (C : (I → Ω) → Type u) [∀ e, Lattice (C e)] [∀ e, Ranked (C e)]
    [∀ e, Lowers (C e)] [∀ e, OrderBot (C e)] where
  test : Assay X Ω
  read : I → Reading Ω
  book (e : I → Ω) : OrderSheet U X (C e)
  sound : test.Sound U.f
  constants (c : ℝ) : test.Regular U.f read (fun _ => c)
  files {c} : Cheap U c → ∀ a : test.arrays U.f, ∀ e, (book e).Files (rollTab c a.val)
  test_total {c} : Cheap U c → ∀ a : test.arrays U.f, Test test U (test.total c a.val)
    (fun e => rk ((book e).take (rollTab c a.val)))

namespace Desk

variable {U : UFrame I} {X : I → Type} {Ω : Type} [MeasurableSpace Ω]
    {C : (I → Ω) → Type*} [∀ e, Lattice (C e)] [∀ e, Ranked (C e)]
    [∀ e, Lowers (C e)] [∀ e, OrderBot (C e)]
    (g : Desk X U Ω C) {c d : Price X} {b : Ray X}

abbrev arrays := g.test.arrays U.f
abbrev P := g.test.pressure U.f g.read
abbrev take (e : I → Ω) (c) (a : g.arrays) :=
  (g.book e).take (rollTab c a.val)
abbrev total (c) (a : g.arrays) := g.test.total c a.val

lemma prob : MeasureTheory.IsProbabilityMeasure g.test.prob :=
  g.sound.probability

attribute [local instance] prob

lemma ne_top : (atTop : Filter g.arrays).NeBot := g.sound.directed

lemma directed (a b : g.arrays) : ∃ c : g.arrays, a ≤ c ∧ b ≤ c := by
  have := g.ne_top
  exact ((eventually_ge_atTop a).and (eventually_ge_atTop b)).exists

lemma take_mono (hc : Cheap U c) (hd : Cheap U d)
    {a b : g.arrays} (hab : a ≤ b)
    (h : ∀ᶠ x in U.sites X, 0 < c x → c x ≤ d x)
    (e) : g.take e c a ≤ g.take e d b := by
  apply (g.files hc a e).take_mono (g.files hd b e)
  filter_upwards [h] with x hx
  by_cases hx' : x.2 ∈ a.val x.1
  · simpa [rollTab,hx',hab _ hx']
  · simp [rollTab,hx']

lemma take_sub (hc : Cheap U c) (a : g.arrays) {w} (hw : 0 ≤ w) (e) :
    g.take e (fun x => c x - w) a = lower w (g.take e c a) := by
  rw [← (g.files hc a e).take_sub hw]
  have l := g.files (hc.sub w) a e
  have r := (g.files hc a e).sub hw
  refine le_antisymm (l.take_mono r (.of_forall (fun x => ?_)))
    (r.take_mono l (.of_forall (fun x => ?_)))
  all_goals by_cases hx : x.2 ∈ a.val x.1 <;> simp [rollTab,hx,hw]

lemma clip_take (hc : Cheap U c) (a : g.arrays) {w} (hw : 0 ≤ w) (e) :
    clip (g.take e c a) ⊥ w =
      rk (g.take e c a) - rk (g.take e (fun x => c x - w) a) := by
  rw [g.take_sub hc a hw,clip_eq_gap,sup_bot_eq,gap_eq,sup_of_le_left (lower_le ..)]

abbrev change (c) (w : ℝ) (a : g.arrays) :=
  g.total c a - g.total (fun x => c x - w) a

lemma test_change (hc : Cheap U c) {w} (hw : 0 ≤ w) (a : g.arrays) :
    Test g.test U (g.change c w a) (fun e => clip (g.take e c a) ⊥ w) := by
  simp_rw [g.clip_take hc _ hw]
  exact (g.test_total hc a).sub (g.test_total (hc.sub w) a)

abbrev meter := reading g.test U g.read

variable [U.CI]

lemma meter_mono (hc : Cheap U c) (hd : Cheap U d) {a b : g.arrays} (hab : a ≤ b)
    (h : ∀ᶠ x in U.sites X, 0 < c x → c x ≤ d x) :
    g.meter (g.total c a) ≤ g.meter (g.total d b) :=
  (g.test_total hc a).mono g.read (g.test_total hd b)
    (fun e => rk_mono (g.take_mono hc hd hab h e))

lemma regular (hc : Cheap U c) : g.test.Regular U.f g.read c := by
  have bdd : BddAbove (Set.range (fun a => g.meter (g.total c a))) := by
    obtain ⟨b,hb⟩ := hc
    refine ⟨g.P (fun _ => b), ?_⟩
    rintro _ ⟨a,rfl⟩
    exact (g.meter_mono ⟨b,hb⟩ (cheap_const b) le_rfl (hb.mono (fun _ h _ => h))).trans
      ((g.constants b).upper a)
  refine ⟨⟨fun a => (g.test_total hc a).integrable,
      fun a => (g.test_total hc a).read_tendsto g.read, ?_⟩,
    fun a => le_ciSup bdd a⟩
  exact tendsto_atTop_ciSup (fun _ _ hab =>
    g.meter_mono hc hc hab (.of_forall (fun _ _ => le_rfl))) bdd

lemma meter_total (hc : Cheap U c) :
    Tendsto (fun a => g.meter (g.total c a)) atTop (𝓝 (g.P c)) :=
  (g.regular hc).measures.directed

lemma P_mono (hc : Cheap U c) (hd : Cheap U d)
    (h : ∀ᶠ x in U.sites X, 0 < c x → c x ≤ d x) :
    g.P c ≤ g.P d := by
  have := g.ne_top
  exact le_of_tendsto_of_tendsto' (g.meter_total hc) (g.meter_total hd)
    (fun _ => g.meter_mono hc hd le_rfl h)

abbrev capCost (c) (w : ℝ) := g.P c - g.P (fun x => c x - w)

lemma meter_change (hc : Cheap U c) (w : ℝ) :
    Tendsto (fun a => g.meter (g.change c w a)) atTop (𝓝 (g.capCost c w)) :=
  ((g.meter_total hc).sub (g.meter_total (hc.sub w))).congr
    (fun _ => ((g.test_total hc _).reading_sub g.read (g.test_total (hc.sub w) _)).symm)

lemma clip_mono (hc : Cheap U c) (hd : Cheap U d) {a b : g.arrays} (hab : a ≤ b)
    (h : ∀ᶠ x in U.sites X, 0 < c x → c x ≤ d x) {w} (hw : 0 ≤ w) :
    g.meter (g.change c w a) ≤ g.meter (g.change d w b) :=
  (g.test_change hc hw a).mono g.read (g.test_change hd hw b)
    (fun e => clip_mono_left (g.take_mono hc hd hab h e) ..)

lemma cap_mono (hc : Cheap U c) (hd : Cheap U d)
    (h : ∀ᶠ x in U.sites X, 0 < c x → c x ≤ d x) {w} (hw : 0 ≤ w) :
    g.capCost c w ≤ g.capCost d w := by
  have := g.ne_top
  exact le_of_tendsto_of_tendsto' (g.meter_change hc w) (g.meter_change hd w)
    (fun _ => g.clip_mono hc hd le_rfl h hw)

lemma meter_le (hc : Cheap U c) {w} (hw : 0 ≤ w) (a : g.arrays) :
    g.meter (g.change c w a) ≤ g.capCost c w := by
  have := g.ne_top
  apply ge_of_tendsto (g.meter_change hc w)
  filter_upwards [eventually_ge_atTop a] with b hab
  exact g.clip_mono hc hc hab (.of_forall (fun _ _ => le_rfl)) hw

omit [U.CI] in
lemma cheap_offer {t pin h} : Cheap U (b.offer t pin h) := by
  refine ⟨max h 0,.of_forall (fun x => ?_)⟩
  by_cases hx : x.2 ∈ b.domain t pin x.1 <;> simp [Ray.offer,hx]

lemma curve_cap (t pin h) {w} (hw : 0 ≤ w) :
    b.curve g.P t pin h - b.curve g.P t pin (h-w) =
      g.capCost (b.offer t pin h) w := by
  unfold Ray.curve capCost
  congr 1
  apply le_antisymm
  · refine g.P_mono cheap_offer (cheap_offer.sub _) (.of_forall (fun x => ?_))
    by_cases hx : x.2 ∈ b.domain t pin x.1 <;> simp [Ray.offer,hx]
  · refine g.P_mono (cheap_offer.sub _) cheap_offer (.of_forall (fun x => ?_))
    by_cases hx : x.2 ∈ b.domain t pin x.1
    · simp [Ray.offer,hx]
    · simp [Ray.offer,hx,hw]

lemma curved : b.Curved g.P := by
  constructor
  · intro t pin
    have mono : Monotone (b.offer t pin) := by
      intro x y h z
      by_cases hz : z.2 ∈ b.domain t pin z.1 <;> simp [Ray.offer,hz,h]
    refine convexOn_of_monotone_midpoint (convex_univ) ?_ ?_
    · intro x _ y _ h
      exact g.P_mono cheap_offer cheap_offer (.of_forall fun z _ => mono h z)
    intro x y z _ _ _ le e
    have h : y ≤ z := by linarith
    have p := g.curve_cap (b := b) t pin y (sub_nonneg.mpr h)
    rw [show y-(z-y) = x by linarith] at p
    have q := g.curve_cap (b := b) t pin z (sub_nonneg.mpr h)
    rw [sub_sub_cancel] at q
    rw [p,q]
    exact g.cap_mono cheap_offer cheap_offer (.of_forall fun z _ => mono h z) (sub_nonneg.mpr h)
  intro t pin h w hw
  rw [secant,g.curve_cap t pin h hw.le]
  rfl

lemma jets_of
    (exists_start : ∃ s, b.Start s)
    (upper : ∀ {st j w : ℝ}, b.Start st → 0 < j → ∀ {c}, b.Within U st j c →
      0 < w → g.capCost c w ≤ w * b.simplex j)
    (later : ∀ {st j j' w : ℝ}, b.Start st → 0 < j' → j' < j → ∀ {c}, b.Within U st j' c →
      0 < w → ∀ q : ℝ, ∀ L < g.capCost c w, ∀ᶠ t in atTop,
        L < g.capCost (b.offer (st+t) false (t*j-q)) w) :
    b.JetLaw U g.P := by
  refine ⟨g.curved, ?_⟩
  intro j hj
  refine Ray.Evidence.rayAt ⟨g.curved, ?_, ?_⟩ exists_start
  · intro st hs c hc w hw
    rw [capRate, div_le_iff₀ hw,mul_comm]
    exact upper hs hj hc hw
  intro st hs c hc w hw a gt q
  have h : a*w < g.capCost c w := (lt_div_iff₀ hw).mp gt
  obtain ⟨ε,he,he'⟩ : ∃ ε > 0, ε * b.simplex j < g.capCost c w - a*w := by
    have tend : Tendsto (· * b.simplex j) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
        from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (b.simplex j)
    exact ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (tend.eventually (gt_mem_nhds (sub_pos.mpr h)))).exists
  have le := upper hs hj hc he
  obtain ⟨times,ht,bid⟩ := hc
  have cheap : Cheap U c := bid.top
  have le' := g.P_mono ((cheap.sub ε).sub w) (cheap.sub w)
    (.of_forall fun _ _ => sub_le_sub_right (sub_le_self _ he.le) w)
  have h' : a*w < g.capCost (fun x => c x - ε) w := by
    unfold capCost at *
    linarith only [le, he', le']
  obtain ⟨j',hj',bid'⟩ := bid.slack he hj
  filter_upwards [later hs hj'.1 hj'.2 ⟨times,ht,bid'⟩ hw q _ h'] with t later
  rw [g.curved.cap _ _ _ hw,capRate,lt_div_iff₀ hw]
  exact later

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
