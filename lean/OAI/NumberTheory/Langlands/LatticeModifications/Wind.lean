module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge.Good.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-!
# Window actors

For window or any other regime where doing the step after
taking Db.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG

namespace Bench.Setting
variable [Serre.Available.{0}] [Db.Law] [BUP.Law]
variable {I : Type} {U : UFrame I} {B : I → Bench} [U.CI] (s : Setting U B)

abbrev coin := Heart.stepCoin U s.H

end Bench.Setting

/-- Window amplification seam. -/
class WindLaw : Prop where
  metal : ∀ [Serre.Available.{0}] [Db.Law] [BUP.Law] {I : Type} {U : UFrame I} {B : I → Bench} [U.CI]
    {s : Bench.Setting U B} (w : s.Watts),
    w.Coherent → ∃ p, w.wick.Amplifies s.coin p

namespace PIT.Folio.Liner
variable [Serre.Available.{0}] [Db.Law] [BUP.Law]

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} [F.U.CI] {L : Lab ι} {m : Seal.Mode} {b : ℕ}
  {s : F.Setting} (l : F.Liner s)

abbrev glass (L m) : F.studio.Gauge L m (Heart.step F.U s.H) := ⟨l.view,s.coin⟩

abbrev wind (w : s.Watts) (r : (l.glass L m).Ready) : F.Prompt L m F.thread :=
  ⟨s,l,s.coin,r,w.wick⟩

variable {l} {w : s.Watts} (r : (l.glass L m).Ready)

lemma Tracks.glass (h : l.Tracks) : (l.glass L m).Good :=
  ⟨Heart.stepTails _ _,h.scale⟩

lemma Tracks.ready [CastLaw] [CanvasLaw] (h : l.Tracks) (v : F.bill.Production L b) :
    Nonempty (l.glass L m).Ready :=
  ⟨h.glass.ready v.valid⟩

lemma Bare.wind (h : l.Bare) (o : F.Open) : (l.wind w r).Valid :=
  ⟨o,h.toTracks,w.wickGood,.inr h.iso⟩

lemma Bare.winds [WindLaw] [ScreenLaw] (h : l.Bare) (v : F.bill.Production L b)
    (o : F.Open) (c : w.Coherent) :
    ∃ p, w.wick.Amplifies s.coin p ∧ ∃ e,
      (l.wind w r).Lights e ∧ (l.wind w r).Displays e p := by
  obtain ⟨p,hp⟩ := WindLaw.metal w c
  have k : (l.wind w r).Screening p := ScreenLaw.go v (h.wind r o) hp
  refine ⟨p,hp,?_⟩
  obtain ⟨t,ht⟩ := p.concert.exists_posts F.studio.test.T.bar
  obtain ⟨e,a,_,d⟩ := k t ht
  exact ⟨e,a,d⟩

end PIT.Folio.Liner
end OAI.NumberTheory.Langlands.LatticeModifications
