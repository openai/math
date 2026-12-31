module

public import OAI.NumberTheory.Langlands.LatticeModifications.Apron.ApronStep
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.PackWire

/-! # Aprons exhibit packet rewinds -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} (M : Machine I) (i : I)

private theorem swap_hom {N : Ac} [Tensor N] (x y z : N) :
    (tSwapRight x y z).hom =
      (tAssoc ..).hom ≫ₐ x ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv := by
  rw [← Mor.seq_assoc]
  exact (tAssoc ..).seq_hom_eq_iff.mp (tSwapRight_assoc ..)

/-- A block-step identity, when the auxiliary of a term
is the plug value, and the complete base is built by extending. -/
theorem turn_step (g : Grade) (P : Apron (M.N i)) (x a) :
    ((P.extend ((M.R i).v g)).step x a).hom =
      M.turn i a ⟨g,P.plug x⟩ ⟨g,P.plug (x ⊗ₒ a)⟩ rfl (P.step x a) := by
  rw [Apron.step_extend, swap_hom]
  simp [Machine.turn,Mor.seq_assoc]


def apronPkt (J : Fidx) (g : J → Grade) (P : J → Apron (M.N i)) (x : M.N i) :
    Pkt (M.N i) Grade := ⟨J, fun j => ⟨g j, (P j).plug x⟩⟩

theorem apronRewind (J : Fidx) (g : J → Grade) (P : J → Apron (M.N i)) (x a) :
    M.Rewinds i (apronPkt M i J g P x) (apronPkt M i J g P (x ⊗ₒ a)) a
      ((Apron.sum (fun j => (P j).extend ((M.R i).v (g j)))).step x a).hom := by
  refine ⟨Equiv.refl _, fun j => ⟨rfl, (P j).step x a, ?_⟩⟩
  have h := Apron.incl_step_sum (fun j => (P j).extend ((M.R i).v (g j))) j x a
  rw [turn_step M i] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
