module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Supply
public import OAI.NumberTheory.Langlands.Cyc.Chamber
public import OAI.NumberTheory.Langlands.JoinJobs

/-!
# A slot roster from a blade screen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open FieldSetup Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

open BLine Cyc Filter

variable {s : Screen R p} {D : Vox R p C} {d : Diary p C}

variable (s D d)

/-- A valid study on each slot chamber which screens each allowed
background at chamber width. -/
structure Screened : Prop where
  fused : D.Fused
  study {target t δ k} (H : Chamber (Cyc.base p 0) target t δ k) :
    ∃ S : Study (Cyc.K p), S.Admissible ∧ H.openSet ⊆ S.region ∧ S.RegOn H.openSet id ∧
      ∀ Z b, d.admits Z b →
        s.admits D S H.openSet (fun z => H.width (pt z)) Z
          (fun z => genRed _ (b z))

def roster (s : Screen R p) : Roster R p where
  admits D d := Screened s D d

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
