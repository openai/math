module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.SlotMarkers
public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedSp

import OAI.NumberTheory.Langlands.Profile.Mass

/-! Prime-radix image modulo a tape profile. Lower only needs fitting target. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotLaws

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [RankQuotients.{0}]
variable {l : t.Label G} (H : SlotLaws l)
variable (ht : t.Valid) {p} (hp : p ∈ t.uses)
variable (e : (P.place p).Eval) (s : Specialization (P.place p)) [s.Good]
variable {f : Profile G} {B : Box L} (hf : f ≤ B.profile)
    {w u : ℝ} (le : w ≤ u) (d : ℝ)

noncomputable abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.tapeArrow (t : Tape P L) (p : Nat.Primes)
    (w u : ℝ) : Mor (t.T w).inB (t.T u).inB :=
  t.radT p w u

set_option quotPrecheck false in
local notation:max "evalAt" w:arg => (show Mor (t.T w).inB (t.S B w).inB from t.ev B w)
set_option quotPrecheck false in
local notation:max "K" d:arg w:arg =>
  e.atSp s (-d) 0 (A := (t.T w).inB) (Port.tape.F l w f)
set_option quotPrecheck false in
local notation:max "J" d:arg w:arg =>
  e.atSp s (-d) 0 (A := (t.S B w).inB) ((Port.slot B).F l w f)
local notation "S" => e.chamber (-d) 0

include H hf

private theorem eval (fit : f.mass ≤ w) :
    (S).pre (evalAt w) (J d w) = K d w ∧
    (S).map (evalAt w) ⊤ ⊔ J d w = ⊤ := by
  have q := H.res_window (P₀ := .tape) (P₁ := .slot B) fit trivial hf s (-d) 0
  constructor
  · unfold Place.Eval.atSp
    rw [← RawPP.Hom.app_pre]
    exact congrArg _ q.1
  · unfold Place.Eval.atSp
    rw [← (e.Q ..).app_top, ← RawPP.Hom.app_map, ← RawPP.Hom.app_sup,
      ← (e.Q ..).app_top]
    apply congrArg
    change (((P.place p).reduce (-d) 0).map _).push ⊤ ⊔ _ = ⊤
    rw [Mor.push_top]
    exact q.2

include ht hp le

omit H hf in
private theorem comm (hw : 0 ≤ w) (x) :
    (S).map (evalAt u) ((S).map (t.tapeArrow p w u) x) =
      (S).map (t.slotArrow p B w u) ((S).map (evalAt w) x) := by
  have sq : t.tapeArrow p w u ≫ₐ evalAt u = evalAt w ≫ₐ t.slotArrow p B w u :=
    ht.radT_ev B hp hw le
  rw [← (S).map_seq, ← (S).map_seq, sq]

theorem tape_lower (hw : 0 ≤ w) (fit : f.mass ≤ u) (hd : 0 ≤ d)
    (h : d ≤ B.lowerDepth p (u-w)) :
    (S).map (t.tapeArrow p w u) ⊤ ≤ K d u := by
  rw [← (H.eval e s hf d fit).1, ← (S).map_le_iff, comm ht hp e le d hw]
  exact ((S).map_mono _ le_top).trans ((ht.lower_zero hp e B le hd h).trans_le bot_le)

variable [ChamberGrade]

theorem tape_mark_lower (hw : 0 ≤ w) (fit : f.mass ≤ u) :
    (S).map (t.tapeArrow p w u) ⊤ ≤ K d u ⊔ e.mark (-d) 0 (B.lowerDepth p (u-w)) _ := by
  have hz : 0 ≤ B.lowerDepth p (u-w) :=
    mul_nonneg (le_max_right ..) B.band.lower_pos.le
  obtain ⟨i⟩ := e.segment d (B.lowerDepth p (u-w))
  have hz := i.mono (H.tape_lower ht hp e s hf le _ hw fit
    (le_max_right ..) (max_le (min_le_right ..) hz))
  rw [i.map, i.top, i.atSp] at hz
  exact le_sup_left.trans hz

theorem tape_mark_upper [HaveTapeDepth] [LengthComplete R.G] (fit : f.mass ≤ w) :
    e.mark (-d) 0 (B.upperDepth p (u-w)) _ ≤ K d u ⊔ (S).map (t.tapeArrow p w u) ⊤ := by
  have carry : (S).map (t.slotArrow p B w u) (J d w) ≤ J d u := by
    unfold Place.Eval.atSp
    rw [← RawPP.Hom.app_map]
    apply (e.Q ..).toHom.mono
    apply (s.spMap ..).inc
    rw [R.gen.pp.map_le_iff]
    exact (H.rad (P₀ := .slot B) hf hp le).1.ge
  rw [← (H.eval e s hf d (fit.trans le)).1, ← (S).pre_sup_map, ← (S).map_le_iff,
    comm ht hp e le d (f.mass_nonneg.trans fit)]
  refine ((e.mark ..).stable _).trans ((ht.slot_mark_upper hp e B le d).trans ?_)
  calc
    _ = (S).map (t.slotArrow p B w u) ((S).map (evalAt w) ⊤ ⊔ J d w) := by
      rw [(H.eval e s hf d fit).2]
    _ ≤ _ := by
      rw [(S).map_sup]
      exact sup_le le_sup_right (carry.trans le_sup_left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotLaws
