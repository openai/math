module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Festival
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Flute
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coil

/-!
# Choir of marker axes for the chamber

We continue in one festival, with a finite index
set for the axes.

The extended system used for grading: marker bath
clipped, adjoined to the active base `y`, with passive pad.
One Bake recipe at each octave choice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

structure Choir (m : Modem E) (s : Frame U) (ι : Type) [Finite ι] extends Festival m s where
  law : toFestival.Sound

namespace Choir

variable {ι : Type} [Finite ι] (z : Choir m s ι)

abbrev flute (i) : Flute m (s i) ι := ⟨z.r i,z.pad i⟩

abbrev rig (pane : I → Type) : Rig U m.R ι := ⟨fun i => (z.flute i).bank (pane i)⟩

abbrev Auto := ∀ i, (z.flute i).b.Auto

lemma valid : ∀ᶠ i in U.f, (z.flute i).Valid z.season := z.law.valid.valid

lemma mass : ∀ᶠ i in U.f, (z.r i).T.mass (z.flute i).b.g.Solo = 1 :=
  z.valid.mono fun _ h => h.mass


lemma rates (pane) : (z.rig pane).Rates m.d where
  marker := tendsto_const_nhds.congr' (z.mass.mono fun _ h => h.symm)
  hidden := by
    have rt : Tendsto (fun i => m.ratio (s i)) U.f (𝓝 1) := by
      refine tendsto_order.2 ⟨fun a l => .of_forall fun _ => l.trans_le (m.ratio_lo _), ?_⟩
      intro a ha
      have : ∀ᶠ i in U.f, 1/(s i).M^8 < a-1 := by growth [s.huge, sub_pos.mpr ha]
      filter_upwards [m.ratio_hi s, this] with i hi k
      linarith
    have h := rt.const_mul (m.d:ℝ)
    rw [mul_one] at h
    refine h.congr' (z.valid.mono fun i hi => ?_)
    exact (m.mass_foyer (s i) (z.r i).T hi.rate).symm

def bath (i) := (z.flute i).bath
def soft (i) := clip (woven s i) (z.bath i)

abbrev recipe (j : I → ℕ) : Recipe U z.g z.sky where
  A i := (z.r i).a.A
  B i := (z.flute i).Case
  y := z.y
  D := z.soft
  J := j

lemma recipe_good {j} (h : s.Center j) : (z.recipe j).Good s where
  y := z.law.valid.ground
  d := by
    refine ⟨woven s,woven_mod s,?_⟩
    have : ∀ᶠ i in U.f, 0 < woven s i := by growth unfold [woven] [s.huge]
    exact this.mono fun i hi => ⟨hi, clip_range hi.le _⟩
  center := h


lemma mark_mass (J : Type) [Finite J] :
    ∀ᶠ i in U.f, (z.r i).T.mass ((z.flute i).b.g.Mark J) = Nat.card J := by
  filter_upwards [z.mass] with i hi
  let f := z.flute i
  change (z.r i).T.mass (f.b.g.Mark J) = _
  have c : Nat.card (f.b.g.Mark J) = Nat.card f.b.g.Solo ^ Nat.card J :=
    Nat.card_fun
  change (z.r i).T.mass f.b.g.Solo = 1 at hi
  rw [Thermal.mass, c, Nat.cast_pow, Real.log_pow, mul_left_comm,
    ← Thermal.mass, hi, mul_one]

lemma bass : s.Soft (woven s) z.bath := by
  apply soft_hum
  have h : ∀ᶠ i in U.f, ((s i).M^100+1)^2 * Nat.card ι ≤ (s i).M^500 := by growth [s.huge]
  filter_upwards [z.mark_mass ι,h] with i mass ihi
  refine ⟨_, ?_, ((z.r i).T.hum_lag ((z.flute i).b.g.strips ι)).run (.left _ _)⟩
  refine ((z.r i).T.lagVar_le _).trans ?_
  have d : ((z.flute i).b.g.D : ℝ) = (s i).M^100+1 := by
    change (levels (s i) : ℝ) = _
    simp [levels,Scale.M]
  rw [mass,d]
  exact ihi

lemma bass_close : s.Close z.bath z.soft := z.bass.close_clip

lemma rotation (j) (g : z.Auto) :
    (z.recipe j).Fixed (fun i => (z.flute i).collar (g i)) := by
  apply Eventually.of_forall
  intro i
  change (z.flute i).g.S.run _ (z.soft i) = z.soft i
  simp [soft,bath, clip]
  rw [(z.flute i).collar_bath]


lemma error :
    Tendsto (fun i => 4 * (z.r i).T.rate * Channel.broad.cost (s i)) U.f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  have h : ∀ᶠ i in U.f, |4 * (1/m.size (s i)) * (s i).M^94| < ε := by
    growth [s.huge,hp,m.size_big s]
  filter_upwards [h, z.valid] with i hi v
  rw [Real.dist_eq, sub_zero, v.rate]
  exact hi

end Choir

section
open _root_.MeasureTheory
variable {S : Static} {A : Alphabet} {p : Type} [Fintype p]
    {X : Scene S p} (h : X.Sound) (o : X.rank = 1)
include h o

lemma draw_pair_left {d e : p → S.Flag A} {r : ℝ} (a : ∀ i, r ≤ (d i).pair (e i)) :
    r ≤ (X.draw d).pair (X.draw e) := by
  rw [h.pair_draw]
  conv_lhs => rw [←one_mul r, ←o,h.rank_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (a i) (X.pane i).rank_nonneg) (h.nonneg i)

lemma draw_law {d : p → S.Flag A} {μ : Measure ℝ} (a : ∀ i, (d i).law = μ) :
    (X.draw d).law = μ := by
  have hp : Nonempty p := by
    by_contra k
    have := not_nonempty_iff.mp k
    rw [h.rank_eq] at o
    simp at o
  obtain ⟨i⟩ := hp
  have e : (X.draw d).law = (X.draw fun _ => d i).law := by
    simp [h.law_eq,h.res_draw,a]
  simp [e,h.draw_const,o,a]

lemma draw_hum {d : p → S.Flag A} {v} (hv : 0 ≤ v) (a : ∀ i, Hum (d i) v) :
    Hum (X.draw d) v :=
  ⟨hv, draw_law h o (fun i => (a i).law)⟩

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

