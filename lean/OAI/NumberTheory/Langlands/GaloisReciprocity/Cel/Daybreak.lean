module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Seed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Oxide.Complete
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.TailPole
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Rotor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Heavy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Optics.Halo

/-!
# Deriving the cell explicit formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


private theorem Corona.release (s : Corona L) :
    Release s.E s.S s.Λ s.M s.R where
  pair i := (s.image i).1
  residual i := (s.image i).2
  strip i := by
    obtain ⟨b,h⟩ := (s.image i).2
    exact Optics.strip s.finite h
  bounds i := by
    obtain ⟨b,h⟩ := (s.image i).2
    exact costBound_spec.bounds (s.image i).1 (by cases i <;> simp [Mode.offset]) h
  cost_finite := s.cost_finite
  reflect i j h := by rw [(i.partner j).mp h]; exact s.twin_measure i
  energy := s.energy
  product := s.product
  idem := s.idem
  mass := s.mass
  center := s.center
  tensor := s.tensor
  poles X h := s.continues (mul_pos L.pos (by exact_mod_cast X.dim_pos)) (.wave X h) rfl

theorem derive [Primer] [SignedTheory] : Cellular := by
  intro T E S Λ he hm hs
  let s : Oxide T := ⟨E,S,Λ,he,hs,hm⟩
  obtain ⟨k,e⟩ := s.complete
  have h := k.release
  rw [e] at h
  exact ⟨_,_,h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
