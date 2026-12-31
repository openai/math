module

public import OAI.NumberTheory.Langlands.LatticeModifications.Screening
import OAI.NumberTheory.Langlands.ActionA.SoundBridge

/-! # Standard data for the action construction -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
open DG

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]

/-- Data-only portion, with a sound target and its induced active structure. -/
structure SanePrompt (F : Folio M D ι) (L : Lab ι) (m : Seal.Mode)
    (A : Ac.{0}) [Tensor A] where
  s : F.Setting
  l : F.Liner s
  Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (Heart.step F.U s.H)
  ready : (Studio.Gauge.mk l.view Y : F.studio.Gauge L m _).Ready
  rank : A → ℝ
  R : AF A s.E
  T : Orch s.E A
  sound : T.Sound
  z : (ActionA.regular A).ModData (T.action sound) R
  vault : z.active.Vault F.room
  render : Bench.Thread.Renderer F.U M.bench R
  tie (x) : IsoA (s.see x) (R (render.via x))

abbrev SanePrompt.q (c : F.SanePrompt L m A) : F.Prompt L m A :=
  ⟨c.s,c.l,c.Y,c.ready,c.rank,c.R,c.T.action c.sound,c.z,_,c.vault,c.render,c.tie⟩

structure Client (F : Folio M D ι) (L : Lab ι) (m : Seal.Mode)
    (A : Ac.{0}) [Tensor A] extends F.SanePrompt L m A where
  v : toSanePrompt.q.Valid
  p : Performance Y.metal.C A
  amp : toSanePrompt.q.c.Amplifies Y p
  t : Concert toSanePrompt.q.House A
  post : p.concert.Posts t

def Client.Show (c : F.Client L m A) :=
  ∃ e, c.q.Lights e ∧ c.q.Sends e c.t ∧ c.q.Displays e c.p

variable {q : F.Prompt L m A} {p : Performance q.Y.metal.C A}

lemma exists_sanePrompt (v : q.Valid) (a : q.c.Amplifies q.Y p) :
    ∃ c : F.SanePrompt L m A, c.q = q := by
  have h := (Orch.coherent p.sound).of_all a.H0.some
    (fun _ => ⟨_, ⟨q.ready.tails.settle.app _⟩⟩)
  have g := v.good.active
  obtain ⟨s,l,Y,r,k,R,b,z,B,V,i,j⟩ := q
  change b.Coherent at h
  obtain ⟨T,t,rfl⟩ := ActionA.from_orch h
  change z.active = B at g
  subst B
  exact ⟨⟨s,l,Y,r,k,R,T,t,z,V,i,j⟩,rfl⟩

lemma screening_of_show (h : ∀ c : F.Client L m A, c.Show)
    (v : q.Valid) (a : q.c.Amplifies q.Y p) : q.Screening p := by
  obtain ⟨c,rfl⟩ := exists_sanePrompt v a
  exact fun t post => h ⟨c,v,p,a,t,post⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
