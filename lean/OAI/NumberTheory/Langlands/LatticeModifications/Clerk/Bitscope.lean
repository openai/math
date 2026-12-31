module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.ScopeExists
import OAI.NumberTheory.Langlands.Jordan
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bits

/-! Scanning the ambient offset mask. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} (Ω : Worth.Mask S)

lemma mass_add : Mask.Add (Worth.mass Ω) :=
  (Jordan.maskAdd_real _).inf Ω

lemma mass_nonneg (a) : 0 ≤ Worth.mass Ω a :=
  MeasureTheory.measureReal_nonneg

lemma scope_exists (h : 0 < Worth.mass Ω Ω) :
    Nonempty (LongBridge.Scope (Worth.mass Ω) Ω) :=
  LongBridge.Scope.exists' (mass_add Ω) (mass_nonneg Ω) h

lemma lit_offset (a) : Mask.lit (Worth.mass Ω) (Mask.bits a) ≤
    Mask.lit (Worth.mass Ω) (Mask.bits Ω) :=
  lit_region (fun _ h => by
    rw [Worth.mass,h.symm.eq_bot]
    exact (Jordan.maskAdd_real _).bot) a

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
