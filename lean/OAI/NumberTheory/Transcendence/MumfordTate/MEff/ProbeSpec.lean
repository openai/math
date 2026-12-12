module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.Grid
public import OAI.NumberTheory.Transcendence.Geo.SA.PathRep
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Line

/-!
# Effective checks on Betti probe data

Semidecide validity and produce a complexity bound given probe data
and an algorithm for monodromy along semialgebraic loops.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate

instance : ERep L.Base :=
  ⟨fun B => getE B.line ∧ₑ getE B.a⟩

instance {B : L.Base} {U F T : Type}
    [ERep U] [ERep F] [ERep T]
    [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T] :
    ERep (M.Probe B U F T) :=
  ⟨fun P => getE P.mon ∧ₑ getE P.η ∧ₑ getE P.b⟩

/-- Probe routines for effective measurements. -/
class ProbeEff : Prop where
  valid : Can (ALL (U F T : Type)
    [ERep U] [ERep F] [ERep T]
    [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T],
    finData U ⟶ₑ finData F ⟶ₑ finData T ⟶ₑ
    INPUT (B : L.Base) (P : M.Probe B U F T), ALL _ : P.HasMon, semi P.Valid)
  bounds : Can (ALL (U F T : Type)
    [ERep U] [ERep F] [ERep T]
    [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T],
    finData U ⟶ₑ finData F ⟶ₑ finData T ⟶ₑ
    INPUT (B : L.Base) (P : M.Probe B U F T),
    ALL (_ : P.HasMon) (h : P.Valid),
    FIND A : ℕ, ∀ s, (P.flat h s).Complexity A)

end OAI.NumberTheory.Transcendence.Effective
