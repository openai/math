module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chord

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

variable {R : Roster} {S T U : Shape R} {A : Ordnance S} {B : Ordnance T} {C : Ordnance U}
    {σ τ ρ : Type} {P : Counter S σ} {Q : Counter T τ} {W : Counter U ρ}

lemma Booking.Pass.comp {x : A.Booking P} {y : B.Booking Q} {z : C.Booking W}
    {f : P.Map Q} {g : Q.Map W} (q : y.Pass z g) (p : x.Pass y f) :
    x.Pass z (g.comp f) := by
  obtain ⟨h⟩ := p
  obtain ⟨k⟩ := q
  exact .mk fun _ _ j => h (k j)

variable [Finite σ] [Finite τ]

lemma Chord.Reserved.after {P' : Counter S σ}
    {x : A.Booking P} {y : A.Booking P'} {z : B.Booking Q}
    {c : Chord A σ B τ} {f : P.Map P'} {g : P'.Map Q}
    (q : c.Reserved y z g) (p : (refl A σ).Reserved x y f) :
    c.Reserved x z (g.comp f) :=
  ⟨q.subway.comp p.subway, fun h => (q.pass h).comp (p.pass trivial)⟩

lemma Chord.Reserved.thenEq {Q' : Counter T τ}
    {x : A.Booking P} {y : B.Booking Q} {z : B.Booking Q'}
    {c : Chord A σ B τ} {f : P.Map Q} {g : Q.Map Q'}
    (p : c.Reserved x y f) (q : (refl B τ).Reserved y z g) :
    c.Reserved x z (g.comp f) :=
  ⟨q.subway.comp p.subway, fun h => (q.pass trivial).comp (p.pass h)⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
