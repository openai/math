module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Fidelity

/-! # Sound rows after realizing a musical prism -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {A : Blend R} {g : Prism R (E.L.obj A.val)}
variable {W U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K L : Type} [Fintype K] [Fintype L]


variable {k n : ℕ} {p ε : ℝ}

open Receiver MixScore

lemma Music.sessions (m : Music F g n k p ε) (pos : 0 ≤ ε) :
    ∃ M : Three → Layout F.B,
      (∀ j, (M j).Valid k) ∧ (∀ j, lengthR R (M j).D ≤ p) ∧
      ∀ {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [Flex D]
        (r : Receiver F D)
        {K L : Type} [Fintype K] [Fintype L] (s : K → ↥g.code) (t : L → ↥g.code),
        Fintype.card K ≤ n → Fintype.card L ≤ n →
        Sounds (fun j => (M j).map r.d)
          ((r.view g).rel (fun i => (s i).1) (fun i => (t i).1)) p ε
          (((n+n:ℕ):ℝ)*ε + 5*ε) := by
  obtain ⟨W,U,N,c,w,a,eq,signed,⟨Q,q,u,h⟩,R',q',u',h'⟩ := m
  let M : Three → Layout F.B
    | none => R'
    | some _ => Q
  refine ⟨M,(fun | none => q' | some _ => q),(fun | none => u' | some _ => u),?_⟩
  intro D _ _ _ _ r K L _ _ s t lo hi
  rw [r.rel_unfold]
  let b := Sum.elim s t
  let o : K ⊕ L → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have cnt : Fintype.card (K ⊕ L) ≤ n+n := by
    rw [Fintype.card_sum]; exact Nat.add_le_add lo hi
  have one := h r (fun _ : Unit => w.note) (by simp) (fun _ => rfl)
  refine ⟨_,(r.fidelity (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt) pos) eq signed b o).right
    (mul_nonneg (Nat.cast_nonneg _) pos) pos, ?_⟩
  rintro (_|(_|_))
  · exact r.hear _ o c (h' r _ cnt (fun i => ⟨b i,rfl⟩))
  · exact r.solo _ one false
  · exact r.solo _ one true

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
