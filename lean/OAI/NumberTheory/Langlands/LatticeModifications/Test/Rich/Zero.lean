module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
import OAI.NumberTheory.Langlands.PriceCuts
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Euler determination by packet labels -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory Limits DG Lab

variable {ι : Type} {T : Test ι} {C : DGCat.{0}} [Stable C]
    {P : Price C.triCat} {n : ℕ}

lemma Rich.labelled (t : T.Rich n) (x : ι → ℚ) :
    ∃ a : T.Packet, T.rank a = 1 ∧ T.label a = x := by
  obtain ⟨_,_,⟨p⟩⟩ := t.pencil (σ := Empty) ⟨x,0⟩ (fun i => i.elim)
  exact ⟨_,p.rank 0, (p.label 0).trans (by simp [Stencil.label])⟩

lemma Rich.euler_zero (t : T.Rich n) (p : T.Priced P n) (X : (T.Rep C).Obj)
    (z : ∀ a, IsZero ((T.atPacket C a).obj X)) :
    T.euler P X = 0 := by
  refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective (Rat.cast_injective)) ?_
  intro x hx
  choose y hy using fun i => hx i (Set.mem_univ _)
  have e : rc (qr y) = x := by
    ext i
    change (((y i : ℚ) : ℝ) : ℂ) = _
    simpa using hy i
  obtain ⟨a,r,l⟩ := t.labelled y
  have h := p.represents X a
  rw [P.Z_zero (z a),r,l,e] at h
  simpa using h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Test
