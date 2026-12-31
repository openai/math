module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.CanPawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Vault
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook
import OAI.NumberTheory.Langlands.LatticeModifications.Royal

/-!
# Horizontal silence of the pawn

For a pawn whose tests kill one vector, we pull back the
vanishing of derivatives along that horizontal direction
from the catalog of the pawn.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open Supply Emission PIT Wall Teller Lab XP

variable [Serre.Available.{0}] [LegacyLaw] [XP.Service] [BookLaw] [AngleLaw]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} {v : F → ℝ}

theorem Pawn.Fits.silent {P : Pawn x U F m p}
    (h : P.Fits b n) (null : ∀ i, (P.Q i).L v = 0) (mode) :
    (P.scene.sec mode).P.Silent (duo v 0) := by
  have run := h.legacy h.fea
  have c := run.stock.inPrint
  have a := (h.t.valid mode mode).license.bench
  obtain ⟨-, _, _, _, -, at'⟩ := run.sustain mode
  have e := Route.enters_id (wedge F P.a).cone
  have r := (Scene.Points.iff_at a c.bench e).mpr at'
  refine Chart.Quiet.pull ?_ a c.bench e.toSafe
    (fun _ hz => r.quotes ((wedge F P.a).cone.tube_subset_ctube hz))
  refine c.silent (v := duo v 0) tendsto_const_nhds (.of_forall ?_)
  intro i _ X
  rw [← royal_vec, ← Route.comp_vec]
  change Euler.diff (Euler.dir (rc (((P.path i).comp _).vec v))) _ = _
  rw [P.rail]
  have w := (h.drawer i).register
  refine w.laws.line ?_ X (w.top X)
  change (P.Q i).desk.trivialOn _ _
  rw [Counter.desk_trivial, Counter.dir_old_vec, Counter.H_hor, null]
  exact fun _ _ _ _ _ _ => map_zero _

variable {R : Roster} {S : Wall.Shape R}
  {G : Type*} {Q : G → Counter S F}
  {D : ∀ X, Deposit (m.station U F) (x.wide p m) (Q X)}
  {t : Narrow x} {a : ℚ}
  {adm : ℕ+ → ∀ X, (Q X).E → Prop}

theorem CanPawn.silent (h : CanPawn t a D b n adm)
    (null : ∀ d, ∃ X fee, adm d X fee ∧ (Q X).L v = 0) (mode) :
    (t.gadget U F a m mode).V.P.Silent (duo v 0) := by
  choose X fee g using null
  obtain ⟨w, e, -⟩ := h X fee (fun d => (g d).1)
  exact e.silent (fun _ => (g _).2) mode

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
