module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Theater

/-! # Generation and bin-exchange criteria at theater -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  [Serre.Available.{0}]
  {Q : Floor r h e}
  {paint : Worth.Paint S r} {x : Qty} {b : Batch M.N} {j : ℚ}
open LongBridge
open scoped Ac

def Premiere (Q : Floor r h e) (paint : Worth.Paint S r)
    (x : Qty) (j : ℚ) (f : e.P.O.Fee) : Prop :=
  e.P.O.Valid f ∧
    ∃ m : Mint s, ∃ u A, Solid l A ∧ Clear l A Ω ∧
      Glitter m e.P (twine Q x) j u ∧
      e.toll false f ≤ m.stamp u A ∧
      ∃ F, Fund Q paint false F x j ∧ e.toll false F = m.stamp u A

namespace Theater

open Topology.Langlands

variable (t : Theater Q paint x b j)
include t

lemma wood (d : Bool) : t.D.Wood (Salary.pick s d) := by
  cases d
  · exact t.wages.lust.pair.wood
  · exact t.wages.mirror.wood

lemma sane : s.Sane := t.splendor.basic.eagle.air.sane

lemma tight : t.D.Tight := by
  intro c C le u v hu h
  rw [t.wages.lust.fits]
  rintro z (hv|⟨g,hg,k⟩)
  · exact Or.inl (h.trans hv)
  exact Or.inr ⟨g,(inf_le_inf_left Ω le) hg,k.down h t.sane.native⟩

variable [r.U.CI] {i : Tape M b b} (hi : wireMap r.U L i = aid _)
  {f g : e.P.O.Fee} {G : Sb ((par Q x b).delta Ω j)}
include hi

theorem exchange {d Z} (fund : Fund Q paint d f x j) (hg : e.P.O.Valid g)
    (cue : Funds t.D (e.toll d f) (e.toll (!d) g) j Z)
    (paid : ∀ c ≤ Z, seat Q x b j d f i c ≤ G) :
    seat Q x b j (!d) g i Z ≤ G := by

  have hf := fund_valid t.splendor.basic fund
  exact t.grip.exchange (t.ticket d hf hi) (t.wages.royal fund).eligible
    (toll_nn t.splendor.basic d hf) (t.capture d hf).ge paid (t.ticket _ hg hi)
    (t.wages.paid hg).1 (toll_nn t.splendor.basic _ hg) (t.capture _ hg) cue

variable [(l.roster Unit).Valid] [T2Space (Label S)] [BorelSpace (Label S)]

theorem generate (ok : letI := l.action; l.geometry.OK) (k : IsCO (box l))
    (p : Premiere Q paint x j f)
    (diag : ((par Q x b).beta Ω j Ω).range ≤ G)
    (paid : ∀ c ≤ Ω, seat Q x b j false f i c ≤ G) :
    G = ⊤ := by
  obtain ⟨hf,m,u,A,sol,clear,gl,le,F,fund,eq⟩ := p
  have eg := (t.wages.royal fund).eligible
  rw [eq] at eg
  refine t.grip.generate (t.ticket false hf hi) (t.wages.lust.glow t.tight
    t.grip.pos.le gl sol clear eg ok k) ?_ diag paid
  rw [t.capture false hf]
  exact t.grip.law.anti (t.wages.paid hf).1 eg.flat le

end Theater

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
