module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Sound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Subadditivity of point response -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}

/-- Acoustics of a stage before thin estimates. -/
structure Acoustic (T : HStage R W) (l : t.Label G) (s : Sample P G)
    (K : Subgroup (TimeGroup G)) (V : Set (TimeGroup G))
    (act : TimeGroup G → Point T.H → Point T.H) : Prop where
  base : Weather l s
  lamp : Lantern l s T
  card : Card T l s K
  one : 1 ∈ V
  closed : IsClosed V
  stable : ∀ z, ∀ k ∈ K, z*k ∈ V ↔ z ∈ V
  sight : ∀ z ∈ V, ∀ x, Sighting s x (act z x) ((z * ·) '' (K : Set (TimeGroup G)))
  same : ∀ z, ∀ k ∈ K, act (z*k) = act z
  cont : ∀ x, Continuous (fun z => act z x)
  here : ∀ x, act 1 x = x

def size (t : Tape P L) (a b : Profile G) : ℝ :=
  t.mult * (b.mass - a.mass)

namespace Acoustic

open _root_.MeasureTheory TimeGroup
variable {T : HStage R W} {K : Subgroup (TimeGroup G)} {V : Set (TimeGroup G)}
    {act : TimeGroup G → Point T.H → Point T.H}
    (h : Acoustic T l s K V act) {a b c : Profile G} {w : ℝ}

def hear (_h : Acoustic T l s K V act)
    (x : Point T.H) (M : T.H.C) (w : ℝ) (a b : Profile G) : ℝ :=
  x ((T.jet T l s w a b).c M)

include h

lemma size_nonneg (le : a ≤ b) : 0 ≤ size t a b :=
  mul_nonneg h.lamp.mult_pos.le (sub_nonneg.mpr (Profile.mass_le_mass le))

lemma rank (ab : Step l K w a b) : ((T.slots l).grade w a b).rank = size t a b :=
  h.card.g_rank (h.card.steps ab)

variable (x : Point T.H) (M : T.H.C)

lemma subadd (ab : Step l K w a b) (bc : Step l K w b c) :
    h.hear x M w a c ≤ h.hear x M w a b + h.hear x M w b c := by
  rw [add_comm]
  exact x.short_le (h.lamp.exact (h.card.steps ab) (h.card.steps bc) M)

variable [TotalKit R] [IntervalAPI]

lemma factor (ab : Step l K w a b) :
    h.hear x M w a b = t.mult * T.through T l s x a b M :=
  (h.lamp.width (h.card.steps ab) x M).symm

lemma bundle [IsBundle M] (ab : Step l K w a b) :
    h.hear x M w a b = size t a b * T.H.rk M := by
  rw [h.factor x M ab, (h.lamp.probe (h.card.steps ab) x).bundle, size, mul_assoc]

lemma mute (ab : Step l K w a b) (e : a.mass = b.mass) :
    h.hear x M w a b = 0 := by
  rw [h.factor x M ab, (h.lamp.probe (h.card.steps ab) x).vanish (sub_eq_zero.mpr e.symm),
    mul_zero]

lemma like (ab : Step l K w a b) (bc : Step l K w b c) (e : b.mass = c.mass) :
    h.hear x M w a c = h.hear x M w a b := by
  refine le_antisymm ?_ (x.epic_le (h.lamp.exact (h.card.steps ab) (h.card.steps bc) M).epic)
  simpa only [h.mute x M bc e, add_zero] using h.subadd x M ab bc

lemma arrow {M N : T.H.C} [IsBundle N] (f : Mor M N) (ab : Step l K w a b) :
    x.arrow ((T.jet T l s w a b).c.map f) = size t a b * T.H.rk N -
      h.hear x f.range.quot w a b := by
  rw [x.arrow_eq, ← x.read.rk_precomp (T.jet T l s w a b).exactC.rightExact,
    ← h.bundle x N ab]
  rfl

end Acoustic

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
