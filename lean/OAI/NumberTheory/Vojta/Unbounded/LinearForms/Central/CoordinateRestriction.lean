module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
import OAI.NumberTheory.Transcendence.Shared.LinearNormalization

/-!
# Coordinate wires

Feed the Taylor motion into the horizontal interpolation lemma along
any of the coordinate lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial HorizontalPacket

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)

def shape [NeZero r] : Shape d s where
  wt := J.wt
  mono := J.monotone_wt
  onto := J.wt_onto

def axis : Fin r → Polynomial R :=
  Function.update (Polynomial.C ∘ base) i Polynomial.X

open OAI.NumberTheory.Transcendence.Shared.LinearNormalization in
private theorem degree_axis :
    (eval₂Hom (Int.castRingHom (Polynomial R)) (axis base i) F).natDegree ≤
      F.totalDegree := by
  let b := Function.update base i 0
  let v := fun k ↦ if k = i then (1 : ℤ) else 0
  have heq : axis base i = fun k ↦
      Polynomial.C (b k) + Polynomial.C (algebraMap ℤ R (v k)) * Polynomial.X := by
    ext1 k
    by_cases h : k = i <;> simp [axis, b, v, h]
  rw [heq]
  exact natDegree_line_le F b v

/-- The motion evaluated on a coordinate line. -/
def wire : G d (Polynomial R) :=
  J.motion F (axis base i)

theorem eval_wire (t : R) :
    Unitriangular.map (Polynomial.evalRingHom t) (J.wire F base i) =
      J.motion F (Function.update base i t) := by
  unfold wire
  rw [map_motion]
  congr 1
  funext k
  by_cases h : k = i <;> simp [axis, h]

theorem horizontal_wire [NeZero r] {D : ℕ} (hs : 0 < s) (hD : s ≤ D)
    (hF : F.totalDegree ≤ D) :
    Horizontal J.shape (J.wire F base i) D where
  pos := hs.trans_le hD
  deg := by
    rintro ⟨j, k, hjk⟩
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      simp only [entry, wire, motion_succ]
      exact (degree_axis ..).trans <| (totalDegree_hasse_le ..).trans <|
        (Nat.sub_le ..).trans <| J.degree_row F j hD hF
  dvd := by
    intro A _ f x z root
    rw [wire, map_motion, map_motion]
    refine J.dvd_motion F ?_ root.i root.j
    intro k
    by_cases h : k = i <;> simp [axis, h]

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
