module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rope
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# Role growth induces isomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
  {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}

theorem Reroles.refuge [EdenLaw] (h : x.Reroles U a b p s F m) (c : Seal.Mode) :
    (((x.resize b).stage U).hedge m F).Refuge (((x.resize b).scene U F m).gen c)
      (h.toGrowth.includes F m).graph := by
  obtain ⟨_,ha⟩ := h.src
  obtain ⟨_,hb⟩ := h.tgt
  refine (h.toGrowth.includes F m).refuge ?_ ha.hedge_soil.role (hb.green c)
  exact {
    face := rfl
    region := h.back
    guard := .of_forall fun _ _ _ _ _ _ _ => trivial
    lane := ⟨_,ha.decks.leading,ha.decks.leading.2.mono fun _ r => r.has.1⟩ }

end Years

theorem realizeRerole [EdenLaw] [SealLaw] [DayLaw] [EnlargeLaw] [CanvasLaw] [CastLaw] :
    ReroleLaw where
  iso h := h.enlarges.iso_of_resolves (h.refuge _).resolves

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
