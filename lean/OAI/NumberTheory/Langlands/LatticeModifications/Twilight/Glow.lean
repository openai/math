module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View.Sunup
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Shadow.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Gather
import OAI.NumberTheory.Langlands.LatticeModifications.LibraryValid

/-!
# Agenda via a shadow cone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open Legation Tender

variable [GenericKit.{0}] [VelocityKit.{0}] [Vesper] {B : Backdrop}
    {good : ∀ o : Outpost B, S.Scope o.p → Prop}

theorem glow
    (guide : Cafe.Guide S B good)
    (inc : ∀ o l, good o l → o.Income l) :
    Daisle S B good where
  globe {D} _ {X W v rs f x} h welcome := by
    have lib (w) : (B.lib S).Strong w :=
      ⟨B.rep.valid _ _, fun h _ => B.rep.lib_mul_isIso _ h⟩
    let d : D := Classical.ofNonempty
    obtain ⟨L,e⟩ := h
    have pitch {I} (U : UFrame I) (i) := (e i).pitch (good := good) U (welcome i)
    suffices sh : Shadow f (((rs d).pool v.style x Unit).far ()).tender
        v.tie (.id X) (fun i => (rs i).row v.style x) d from sh.globe lib
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
    · intro I U
      have p := pitch U d
      exact supple_hike (inc _ _ p.welcome) lib p.works p.climate p.fits
    · intro I U A z hz y pass i
      apply (e i).sailing.win hz
      exact guide.transfers (pitch U d) (pitch U i)
        (Vesper.shares _ _ _ _ U) (Vesper.shares _ _ _ _ U) A z hz y pass
    · intro I U A z hz
      obtain ⟨y,pass⟩ := guide.fills (pitch U d) A z hz
      exact ⟨y, _, pass, (e d).sailing.win hz pass, .of_forall fun _ => le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
