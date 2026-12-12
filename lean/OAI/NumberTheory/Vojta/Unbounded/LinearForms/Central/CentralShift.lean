module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJet
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
public import OAI.NumberTheory.ABC.Transport.BoxSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra Filter Real NumberField HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Box)

def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val

/-- Some size and shape of mask group (depending only on Witt length
and number of encoding variables) permit central transport. The scale
and aperture then determine a constant controlling row costs uniformly
in the field and encoding input; after fixing those, shuttle lengths
may grow polynomially with the interpolation parameter `q`. -/
def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
