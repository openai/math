module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Arena
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Trace appointments, without scheduling constraints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

abbrev Records (s : Siting W) := (s.P.script.theme Rush.Index).Records
abbrev Warranty (s : Siting W) := s.P.act.Warranty W.shop s.P.l (W.fleet s.P.p)

/-- Prepared deck with ordinary data. Not yet asking it to cover our palette. -/
structure Prepared (s : Siting W) (d : Deck Rush.frame) (n : Records s) : Prop where
  under : d.Under s.P.face
  ok : (s.P.target Rush.Index).OK d n

lemma prepare (s : Siting W) (d : Deck Rush.frame) (u : d.Under s.P.face) :
    ∃ n, Prepared s d n := by
  have v := s.ready.viable
  obtain ⟨f,hf,hc⟩ := u.common
  have a : s.P.RankDeck f d ((s.P.patch Rush.Index).button d.tray) :=
    ⟨⟨hf, u, hc⟩, Theme.Patch.ok_button u.valid (v.can u)⟩
  exact ⟨_, u, a.realize_ok v⟩

def position (s : Siting W) (w : Warranty s) (f : Face) (d : Deck Rush.frame)
    (n : Records s) (H : ℝ) : Union.Foyer s.P Rush.Index :=
  ⟨w, Rush.frame, d, f, n, H⟩

/-- Eligible scalar width at a site. An easy way to test this is `Deployment.visit`.
Used so we don't need a separate criterion in terms of the width number. -/
abbrev Eligible (s : Siting W) (H : ℝ) : Prop := ∃ v : Visit s, v.H = H

variable {s : Siting W} {d : Deck Rush.frame} {n : Records s} {H : ℝ}

/-- Activate this position. -/
lemma Prepared.arena (h : Prepared s d n) (w : Warranty s) {f : Face}
    (ne : f.Nonempty) (c : d.Covers f) (hw : Eligible s H) :
    Arena s (position s w f d n H) := by
  obtain ⟨v,rfl⟩ := hw
  exact ⟨v.wide, ⟨ne, h.under, c⟩, h.ok, v.act.wide⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip
