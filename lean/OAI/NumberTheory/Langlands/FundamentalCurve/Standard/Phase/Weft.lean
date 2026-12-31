module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Spool
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Beat.Thaw
public import OAI.NumberTheory.Langlands.LevelStage

/-!
# Two-level loom via slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower ED
open scoped Ac

variable {B : Base} [Ambient B.R] {T : Tower B}
  (A : T.Atlas)

local notation "U" => T.high.stage false
local notation "L" => T.low.stage false
local notation "sam" => T.high.sample

structure LoomReady : Prop where
  setup : SlotSetup A.label sam
  eqn : (sam).D = T.high.D
  high : (U).Horizontal sam false
  all : (U).AllSlots A.label
  low : (L).Valid false
  ok (b : Beat) : b.t ≤ 1/50 → ∀ w, (L).SlotOK A.label w (b.bark Set.univ)

variable [A.Valid] (b : Beat)

variable [B.Valid] [T.Valid] [HaveLevelContact] [SlotJetAPI]
  [ResolutionAPI false] [Division] [HeightSlotAPI] [B.R.TraceKit]

lemma LoomReady.play (r : LoomReady A) (sc : B.heightScalar.Valid)
    (s : Stair T) (up : Uphill s.i) (fit : b.t ≤ 1/50) (c : b.Tender A) :
    ∃ k : Loom s, Loom.Play A b k := by
  have j := r.setup.slotJets
  have a := j.jet r.high r.low le_rfl
  have d := j.jet r.high r.high.toValid le_rfl
  have lo w := r.ok b fit w
  have hi {e} (h : Thin e) w := r.all.ok (c.ok h w)
  let m : BasedTMap (L).F (U).F := s.i.toBasedTMap
  have over : (L).Over U m := by intro X p; exact up.cut (X := X) p
  have mv := j.over a.slots d.slots over
  have w : (0:ℝ) ≤ 2 := by norm_num
  have n : WireClass.all.OK (A.tape.T 2) := A.tapeValid.neutral w
  obtain ⟨α,post⟩ := Spool.post n w a (lo 2) d (hi Thin.univ 2) (mv _)
    (j.post r.high r.low r.high.toValid le_rfl le_rfl s.i.rank_eq
      ⟨1,fun X => by rw [one_mul,zero_mul,add_zero]; exact s.i.deg_eq X⟩
      (Spool.gok a (lo 2)) (Spool.gok d (hi Thin.univ 2)) (mv _) (mv _))
  let k : Loom s :=
    { src := (· ⊗ₒ n.inN)
      j := (U).jet L A.label sam 2 0 (b.bark Set.univ)
      m := fun e => (U).jet U A.label sam 2 0 (b.bark e)
      res := fun _ _ => (U).jetRes U A.label sam 2 0 _ 0 _
      post := α
      lo := spool U L A.label sam n (b.bark Set.univ)
      hi := fun e => spool U U A.label sam n (b.bark e) }
  refine ⟨k,?_,?_,?_,post,?_,?_,?_⟩
  · exact HeightSlotAPI.transform r.setup r.eqn sc (by simp) le_rfl r.low 2 (lo 0)
  · exact fun h => HeightSlotAPI.transform r.setup r.eqn sc (by simp) le_rfl
      r.high.toValid 2 (hi h 0)
  · exact Spool.epi n j.ambient a (lo 2) (by rw [b.whole]; exact b.short.trans_lt (by norm_num))
  · exact fun h g i => Spool.res n w j.ambient d (hi h 2) (hi g 2)
      (b.mono g.measurableSet h.measurableSet i)
  · intro g e h
    have tr := j.translate false (by simp) (1,g) (b.bark e)
    rw [r.eqn,b.right h.measurableSet] at tr
    exact Spool.slide n w d (hi h 2) d (hi (h.slide _) 2) tr
  · intro q e h x D non fee
    exact Spool.pause (c := cold x.eval D) n w d (hi h.thin 2) (hi h.compl.thin 2)
      (b.drowse A.isTape j.ambient h (c.ok h.thin 2) (c.ok h.compl.thin 2)
        (HaveLevelContact.ratContact B _) non fee) (Frost.pull_pad (cold_pad x.eval D) _)

variable [IntervalAPI] [TowerCompletionAPI] [BasedLiftAPI false] [BasedUniqueAPI]
  [∀ M : T.Level, M.CoreScores] [T.ApertureRules] [T.Sized] [T.Fabric]
  [T.high.Table] [T.high.Outlook] [HeightAPI] [Means] [FiniteContactTail T.K]
  [JetLevelAPI] [HaveMesh] [ModesTheory.{0}] [HaveTapeTransfer]

theorem perform (r : LoomReady A) (h : T.HeightSetup) :
    ∃ s : Stair T, Sonata s := by
  obtain ⟨s,u⟩ := mount_stair T
  refine ⟨s,song A h (reach_level _) Beat.finite ?_⟩
  intro b fit
  have c := b.tender A r.setup.slots.ambient fit
  exact ⟨c, r.play A b (h.setup T.high false).scalar s u fit c⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
