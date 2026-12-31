module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PureAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Flags by pure response

Reading slot cuts with a twist, then recovering the pure reaction
as an actual slot score.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet}

public abbrev Twist (b : MountOp S R) (A : Alphabet) :=
  Arith.Frame (b.r.tile A).gen

variable {T : Twist b A} {x : k.Ink T.bundle} {X Y : Shape K} {f : Profile K.G}

/-- Exact agreement with the raw reaction. -/
@[expose] public def Answers (D : LowDeck k b F) (T : Twist b A) (x : k.Ink T.bundle)
    {X : Shape K} (r : (F.slot X).Flag A) : Prop :=
  ∀ t, ∀ ⦃w⦄, X.thick.mass < w → D.read (r.ge t) w = k.react T.bundle x X.thick t w

open Classical in
public def response (D : LowDeck k b F) (T : Twist b A) (x : k.Ink T.bundle)
    (X : Shape K) : (F.slot X).Flag A :=
  if h : ∃ r : (F.slot X).Flag A, Answers D T x r then h.choose
  else ⟨_, (Score.bounded_constant 0).l2⟩

public theorem rank_bundle (T : Twist b A) : T.bundle.rank = 1 := b.r.rank_tile _

namespace Stage

variable (g : Stage P D)
include g

public theorem read_twist (T : Twist b A) (z : (F.slot X).Cut A) :
    k.Read T.bundle X.thick (D.read z) :=
  let h := (g.deck.normal z).read
  ⟨h.le_slot, h.rad, h.split⟩

public theorem occ_twist (T : Twist b A) (z : (F.slot X).Cut A) :
    k.occ T.bundle X.thick (D.read z) =ᵐ[K.κ] F.occ z :=
  g.deck.occ_read z

public theorem capture_twist [PeelAPI] [Ambient R] (T : Twist b A)
    {x} (hx : k.Read T.bundle X.thick x)
    (hr : ∀ H, P.Rel (C := T.bundle) H x x) :
    ∃ u : (F.slot X).Cut A, ∀ ⦃w⦄, X.thick.mass < w → D.read u w = x w := by
  refine g.capture ⟨hx.le_slot, hx.rad, hx.split⟩ (fun H ↦ ?_)
  have h := PeelAPI.calculus g.laws.toValid g.peeler
  simpa using h.reframe (hr H) (b.r.tile A) (.refl _)

variable (h : SignalLaw P T.bundle f x) (hx : Payload K f X.thick)
include h hx

theorem rk_react {t} (z : (F.slot X).Cut A)
    (hz : ∀ ⦃w⦄, X.thick.mass < w → D.read z w = k.react T.bundle x X.thick t w) :
    rk z = (F.slot X).rank * (1 - k.kappa T.bundle x t) := by
  rcases (F.slot X).rank_spec with hr|hr
  · rw [(F.slot X).trivial_cut hr z, (F.slot X).rk_top, hr, zero_mul]
  have hp := (g.slot.slot_rank X).mp hr
  have hnn : 0 ≤ 1 - k.kappa T.bundle x t := by
    obtain ⟨u, hu⟩ := exists_gt (max t f.moment)
    rw [← rank_bundle T, ← h.late (lt_of_le_of_lt (le_max_right ..) hu)]
    exact sub_nonneg.mpr (h.mono ((le_max_left ..).trans hu.le))
  let c : ℝ≥0 := ⟨_, hnn⟩
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  have ho := g.laws.occ_congr (g.read_twist T z) ((h.reaction hx).read t) hw (hz hw)
  have he := (h.reaction hx).uniform t
  rw [rank_bundle T] at he
  have he' : F.occ z =ᵐ[K.κ] (c • X.thick : Profile K.G) :=
    ((g.occ_twist T z).symm.trans ho).trans he
  rw [hr, one_mul]
  apply mul_left_cancel₀ hp.ne'
  rw [← Surface.len, g.slot.len_eq, X.side.mass_congr he', X.side.mass_smul, mul_comm]
  rfl

theorem top_react {t} (z : (F.slot X).Cut A)
    (hz : ∀ ⦃w⦄, X.thick.mass < w → D.read z w = k.react T.bundle x X.thick t w)
    (ht : t ≤ 0) : z = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [g.rk_react h hx z hz, h.origin ht, sub_zero, mul_one, (F.slot X).rk_top]

theorem bot_react {t} (z : (F.slot X).Cut A)
    (hz : ∀ ⦃w⦄, X.thick.mass < w → D.read z w = k.react T.bundle x X.thick t w)
    (ht : f.moment < t) : z = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [g.rk_react h hx z hz, h.late ht, rank_bundle T, sub_self, mul_zero, rk_bot]

theorem range_react {r : Score ((F.slot X).Cut A)}
    (hr : ∀ t, ∀ ⦃w⦄, X.thick.mass < w → D.read (r.ge t) w = k.react T.bundle x X.thick t w) :
    r.InRange 0 f.moment := by
  constructor
  · intro t
    rw [Score.ge_constant]
    split
    · next ht => exact (g.top_react h hx _ (hr t) ht).ge
    · exact bot_le
  · intro t
    rw [Score.ge_constant]
    split
    · exact le_top
    · next ht => exact (g.bot_react h hx _ (hr t) (lt_of_not_ge ht)).le

public theorem responds [PeelAPI] [Ambient R] : Answers D T x (response D T x X) := by
  suffices he : ∃ r : (F.slot X).Flag A, Answers D T x r by
    rw [response, dite_eq_left he]
    exact he.choose_spec
  choose z hz using fun t ↦ g.capture_twist T ((h.reaction hx).read t)
    (fun H ↦ (h.reaction hx).rel H t)
  have ha : Antitone z := by
    obtain ⟨w, hw⟩ := exists_gt X.thick.mass
    intro t u e
    rw [← g.deck.read_apply_le g.slot hw, hz u hw, hz t hw]
    exact (h.reaction hx).antitone hw e
  let r : Score ((F.slot X).Cut A) :=
    { ge := z
      ge_eq := by
        intro t
        apply eq_of_le_of_rk_ge (le_iInf₂ (fun _ e ↦ ha e.le))
        rw [g.rk_react h hx _ (hz t)]
        refine ge_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.left t))) ?_
        filter_upwards [eventually_mem_nhdsWithin] with s hs
        exact (rk_mono (iInf₂_le s hs)).trans (g.rk_react h hx _ (hz s)).le
      iSup_ge_eq_top := top_unique (le_iSup_of_le 0 (g.top_react h hx _ (hz 0) le_rfl).ge)
      iInf_ge_eq_bot := by
        obtain ⟨t, ht⟩ := exists_gt f.moment
        exact bot_unique (iInf_le_of_le t (g.bot_react h hx _ (hz t) ht).le) }
  exact ⟨⟨r, (g.range_react h hx (r := r) hz).l2⟩, hz⟩

end Stage

/-- Layer-cake in the nonnegative bounded case. -/
public theorem pair_ind_interval {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {r : Score L} {b : ℝ} (hb : 0 ≤ b) (h : r.InRange 0 b) (y : L) :
    r.pair (.ind y) = ∫ t in (0:ℝ)..b, rk (r.ge t ⊓ y) := by
  rw [(Score.pair_ind_by_layer h.l2.l1 y).2, intervalIntegral.integral_of_le hb,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall (fun t ↦ ?_))
  dsimp only
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.indicator_of_notMem (fun hm ↦ ht.not_gt hm.1), h.ge_eq_top ht, inf_top_eq,
      ite_eq_left ht, sub_self]
  rw [ite_eq_right ht.not_ge, sub_zero]
  rcases le_or_gt t b with he | he
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, he⟩), inf_comm]
  · rw [Set.indicator_of_notMem (fun hm ↦ he.not_ge hm.2), h.ge_eq_bot he, inf_bot_eq, rk_bot]

namespace Answers

variable {r : (F.slot X).Flag A} (hr : Answers D T x r) (g : Stage P D)
include hr g

public theorem unique {s : (F.slot X).Flag A} (hs : Answers D T x s) : r = s := by
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  exact Score2.ext (funext fun t ↦ (g.deck.read_apply_inj g.slot hw).mp
    ((hr t hw).trans (hs t hw).symm))

variable (h : SignalLaw P T.bundle f x) (hx : Payload K f X.thick)
include h hx

public theorem range : r.InRange 0 f.moment := g.range_react h hx hr

public theorem rk_ge (t) : rk (r.ge t) = (F.slot X).rank * (1 - k.kappa T.bundle x t) :=
  g.rk_react h hx _ (hr t)

public theorem mean (hpos : 0 < X.mass) :
    r.mean = (k.occ T.bundle f x).moment := by
  rw [← Score.pair_ind_top, pair_ind_interval (Side.high.mass_nonneg f) (hr.range g h hx),
    ← h.mean, rank_bundle T]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [inf_top_eq, hr.rk_ge g h hx, (g.slot.slot_rank X).mpr hpos, one_mul]

public theorem crop (m : Y.Starts X) (hy : Payload K f Y.thick)
    {s : (F.slot Y).Flag A} (hs : Answers D T x s) :
    (F.crop m).flag r = s := by
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  have he : Y.thick.mass < w := (Side.low.mass_mono m).trans_lt hw
  refine Score2.ext (funext (fun t ↦ (g.deck.read_apply_inj g.slot he).mp ?_))
  rw [Beam.ge_flag, g.deck.read_crop g.slot m hw, hr t hw, hs t he,
    (h.reaction hx).restrict hy m t hw, inf_comm]
  rfl

end Answers
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
