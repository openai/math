module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolubility
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolveArch
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolveUnram
import OAI.NumberTheory.Transcendence.MumfordTate.G.Pure

/-! # Solubility in systems, for P1 §H-AJ -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

public theorem Solubility.assemblyStep (int : GoodIntegralExtensions) :
    Solubility := by
  intro geo t φ h cmp orb et K _
  have g := good_of_G_E cmp orb (h.tens K) le_rfl
  refine soluble_of_unram g (int _ _ g) (fun hx => cmp _ hx) (fun hx pw =>
    ⟨⟨2,Nat.prime_two⟩, exists_unram g hx (et _ hx) (h.traceAgreement _ hx)
      (h.crPure_general hx pw) _⟩)

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
