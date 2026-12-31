module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Vault

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterSpectrum

/-! The piece of annual spectrum data actually needed to interface with the wheel.

In particular, records year/cell prices for whole plates at a time. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Peak

variable {I : Type} {B : Machine I}

structure Register (p : Lamps B) (R : Turret) (D : Type) where
  zone : Qty → D → Prop
  prices : (t : R.T) → R.M t → D → Vault p

namespace Register

variable {p : Lamps B} {R : Turret} {D : Type}

def spectrum (r : Register p R D)
    (mass : (t : R.T) → R.M t → ℝ) (pos : ∀ t m, 0 < mass t m) :
    Spectrum (R.machine B) D where
  lamp i := p i.2
  weight i := mass i.1
  pos i := pos i.1
  chart i m d b := (r.prices i.1 m d b).cut i.2
  zone := r.zone

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
