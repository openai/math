module

public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart.Eligible
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
public import OAI.NumberTheory.Langlands.LatticeModifications.Piccolo
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Spoken
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper.PiperLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Plays.Tune
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Monocle

/-! # At a desk: live accompaniment via amber -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open Ocarina Orchestra Law

variable [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {o : Office M D}
  (d : Desk F.hedge.st F.edict.head F.reader o)
  [CastLaw] {b} (s : F.bill.Stocked b) (pad : 0 ≤ F.edict.st.pad)
  (pass : (o.lease F.hedge.st).Admits F.edict)

private def seated (pass : (o.lease F.hedge.st).Admits F.edict)
    (s : F.bill.Stocked b) (pad : 0 ≤ F.edict.st.pad) :
    Mute ((F.music o.mask).stage F.U o.lamp) (hear F.roll d.mic.af) F.roll.live where
  q x p h := d.mic.sq (Monocle.valuable_stocked s pad x p h)
  ray _ {_ _} f h i := d.mic.square _ _
    (s.toSetup.pass_packet pass h i (F.edict.program.go_rep f))
  edge e p h i := d.mic.square _ _ (s.cast.pass pass e p h i)

variable [Rollout.Tools]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : Bench.Cart M.bench N} (v : F.hedge.Open)

include d s pad pass v

private theorem seated_play
    (g : ∀ i, Piper (o.lamp i) (k.take i)) :
    Nonempty (Plays (hear F.roll d.mic.af) F.roll.live (v.cart F.eff k)
      ((motors g).radio F.U)) := by
  refine ((score o.mask v g).plays F.U F.roll.live).mute (seated d pass s pad) ?_
  intro x a p h i
  dsimp only [seated]
  erw [d.mic.lo, d.mic.lo, d.mic.hi, d.mic.hi]
  exact ⟨fold_room o d.full v g x a p true,
         fold_room o d.full v g x a p false⟩

private theorem live_music [TensorMeasured N] [AllLengths N] [RankGenerationAPI] [ModelAPI]
    [PortCriterion] (e : k.Sings o.lamp) :
    ∃ (H : I → Heart) (w : Annual H N) (f : AF F.reader.heart.C (Heart.step F.U H).C),
      w.Sound ∧ f.Scales 1 ∧ Nonempty (F.roll.LiveRide (v.cart F.eff k) f (w.stage F.U)) := by
  choose l hl using e
  let g i : Piper (o.lamp i) (k.take i) :=
    ⟨l i, k.weight i, hl i, (d.full i).runs.some, (d.full i).wr, (d.full i).roof⟩
  obtain ⟨play⟩ := seated_play d s pad pass v g
  obtain ⟨t⟩ := play.tune d.factor
  refine ⟨_, (motors g).short, _, ⟨?_,?_,?_⟩, d.scale, t.descend⟩
  · exact fun i => (g i).motor.short_coherent
  · exact fun i => (g i).short_real
  · intro i a c h
    exact ⟨_, (M.bench i).S.tails, inferInstance, (g i).short_vibration a c h⟩

omit s v

public theorem recital [TensorMeasured N] [AllLengths N] [RankGenerationAPI] [ModelAPI]
    [PortCriterion] [CanvasLaw]
    {L : Lab ι} (prod : F.bill.Production L b)
    (v : F.Open) (e : k.Sings o.lamp) :
    F.Playful k L where
  open' := v
  production := ⟨_, prod⟩
  voice m := by
    obtain ⟨_,h⟩ := prod.valid.scan m
    exact muted_voice (seated d pass prod.toStocked pad) h d.mic.faithful
  annual := live_music d prod.toStocked pad pass v.clear e

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
