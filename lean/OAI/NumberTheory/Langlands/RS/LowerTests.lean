module
public import OAI.NumberTheory.Langlands.AutoFamily.AutoModel
public import OAI.NumberTheory.Langlands.RS.IntegralFE
public import OAI.NumberTheory.Langlands.Tempered
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier

/-!
# Inputs to the lower pole proof

Regularity of the local tests at one, for a representation with its conjugate.
A row function with nonzero Fourier transform at zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS
open MGL
open scoped ComplexConjugate

variable (F : Type) [Field F] [NumberField F]

structure LowerTests : Prop where
  regular {n : ℕ} [NeZero n] (π : AutoFamily F n) (v : Place F)
      (ht : (π v).Tempered) (hne : stdCharacter v.Comp ≠ 1)
      {L : (π.toFamily v).V →L[ℂ] ℂ} (hL : (π.toFamily v).IsWh (stdCharacter v.Comp) L) (hn : L ≠ 0)
      (x) {φ} (hφ : IsLocalSB φ) :
    let w := (π.toFamily v).coeff L x
    ∃ I : Mer, IsIntegral .equal (unipLocalQ n v.Comp) w (fun g => conj (w g)) φ I ∧ I ∈ Mer.Reg 1
  row (n : ℕ) [NeZero n] : ∃ Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ, IsPureSB Φ ∧
    Adele.tensor (fun v => (stdCharacter v.Comp).fourierVec (Φ v)) 0 ≠ 0

end OAI.NumberTheory.Langlands.RS
