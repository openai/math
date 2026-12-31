module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliTheorem
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.PhysicalVenue
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.Digit.PeriodClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.Tower.MoveProof
import OAI.NumberTheory.Langlands.Digit.MovesPresentation
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.LocalClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Candidates
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.Verified

/-!
# Annulus pressure: closure

Target for use in LOCAL closures.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped OAI.NumberTheory.Langlands.Period.Canonical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

section
  private theorem flow [Digit.ShellAPI] (p : ℕ) [Fact p.Prime] : Studio.Flow p := by
    intro D _ _ _ S O U gen op _ bdd _ cost
    obtain ⟨k,hk,b⟩ := bdd
    refine ⟨⟨_,_, gen.showsOn b le_rfl hk⟩, ?_⟩
    obtain ⟨c,hc⟩ : ∃ c, ∀ z, BLine.pt z ∈ O → c = (Digit.physical p D).cost (U z) := by
      by_cases h : ∃ z, BLine.pt z ∈ O
      · obtain ⟨z,hz⟩ := h
        exact ⟨_, fun w => cost z w hz⟩
      · exact ⟨0, fun z hz => False.elim (h ⟨z,hz⟩)⟩
    refine (BLine.harmOn_const c).congr (fun x hx => ?_)
    exact ⟨O, op.mem_nhds hx, fun z => hc z⟩

  open scoped ArithmeticGeometry.Langlands.FF.Canonical ArithmeticGeometry.Langlands.Geo.Canonical LocalWD.Canonical in
  private theorem feed : Store.Supply (fun _ _ => Venue.Physical) := by
    let := Digit.shellAPI
    let := Digit.periodAPI
    let := Index.laws_true
    intro p hp ι fin d f k sharp h
    exact Orchestra.supply LExt.theory flow h
end

theorem annuli_theorem :
    ∃ _ : Pricer, AnnuliTheorem ∧ (∀ (p : ℕ) [Fact p.Prime],
      Guarantees p Venue.Physical) := by
  let := Tower.moveAPI
  exact Store.close feed LExt.theory

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
