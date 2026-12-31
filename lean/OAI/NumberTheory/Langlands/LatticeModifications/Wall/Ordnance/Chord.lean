module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Booking
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type}

/-- Price route between two horizontal bases. -/
structure Chord (A : Ordnance S) (σ : Type) (B : Ordnance T) (τ : Type) where
  call : A.Call → B.Call → Prop
  width : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)
  /-- For comparisons within a chamber we will also book a coherent
  realization on all further refinements. -/
  pin : Prop

def Chord.plain (A : Ordnance S) {σ τ : Type} (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) :
    Chord A σ A τ := ⟨Eq, f, True⟩

def Chord.refl (A : Ordnance S) (σ : Type) : Chord A σ A σ := .plain A .id

structure Chord.Reserved [Finite σ] [Finite τ]
    (f : Chord A σ B τ) {P : Counter S σ} {Q : Counter T τ}
    (x : A.Booking P) (y : B.Booking Q) (m : P.Map Q) : Prop where
  subway : m.Subway
  pass : f.pin → x.Pass y m

def ChartBook.booking (b : A.ChartBook σ) (X : A.Rig) : A.Booking (b.q X) :=
  Booking.rig X (b.price X)

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
