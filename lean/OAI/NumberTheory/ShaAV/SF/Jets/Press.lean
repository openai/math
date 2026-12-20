module

public import OAI.NumberTheory.ShaAV.MX.Cut
public import OAI.NumberTheory.ShaFiniteness.Jets.Toeplitz

/-! # Reverse truncated-series encoding -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Jet

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Read a power-series matrix as an operator on length-`k` probes.
The probe index is in *reverse* degree order. -/
def press (k : ℕ) : Matrix ι ι (PowerSeries R) →+* Matrix (ι × Fin k) (ι × Fin k) R :=
  flat.comp (psCut k).toRingHom.mapMatrix

lemma press_coeff (k : ℕ) (M : Matrix ι ι (PowerSeries R)) (x y : ι × Fin k) :
    press k M x y = if x.2 ≤ y.2 then PowerSeries.coeff (y.2.val - x.2.val) (M x.1 y.1)
                    else 0 := by
  change flat (M.map (psCut k)) _ _ = _
  simp [flat_coeff]

end OAI.NumberTheory.ShaFiniteness.Jets.Jet
