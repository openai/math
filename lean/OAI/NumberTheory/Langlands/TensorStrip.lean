module

public import OAI.NumberTheory.Langlands.TensorSbBasic
public import Mathlib.Order.ModularLattice
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Two-chain staircase principle and quotient strips

These lemmas are convenient in conjunction: to test inclusion
in a sum of rectangles in staircase shape, test vanishing under
tensor-product quotients. Used in Paper 2.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac


/-- Staircase principle for two chains. If X increases from ⊥ to ⊤ and Y decreases,
the intersection of the strips X_i ∨ Y_i is below
the join of X_{i + 1} ∧ Y_i. Here stated with slightly fewer requirements. -/
theorem staircase_le {L : Type*} [Lattice L] [IsModularLattice L] {X Y : ℕ → L}
    (hx : Monotone X) (hy : Antitone Y) {Z S : L} {m : ℕ}
    (start : X 0 ≤ S) (stop : Z ≤ X m)
    (strips : ∀ i < m, Z ≤ X i ⊔ Y i)
    (sheets : ∀ i < m, X (i + 1) ⊓ Y i ≤ S) :
    Z ≤ S := by
  induction m generalizing Z with
  | zero => exact stop.trans start
  | succ m ih =>
    let T := X (m + 1) ⊓ Y m
    have s : Z ≤ T ⊔ X m :=
      (le_inf stop ((strips m (Nat.lt_succ_self _)).trans_eq (sup_comm ..))).trans_eq
        (inf_sup_assoc_of_le _ (hx (Nat.le_succ _))).symm
    have k : (T ⊔ Z) ⊓ X m ≤ S := by
      apply ih inf_le_right
      · intro i hi
        exact inf_le_left.trans (sup_le
          ((inf_le_right.trans (hy hi.le)).trans le_sup_right)
          (strips i (by omega)))
      · exact fun i hi => sheets i (by omega)
    calc
      Z ≤ (T ⊔ X m) ⊓ (T ⊔ Z) := le_inf s le_sup_right
      _ = T ⊔ X m ⊓ (T ⊔ Z) := sup_inf_assoc_of_le _ le_sup_left
      _ ≤ S := sup_le (sheets m (Nat.lt_succ_self _)) (by rwa [inf_comm])

variable {C D : Ac} [Abel C] [Abel D] {X Y X' Y' : C}

theorem AF.RightExact.sub_ker_of_epic {F : AF C D} (h : F.RightExact)
    {f : Mor X X'} (hf : f.Epic) :
    F.sub f.ker = (F.map f).ker :=
  (h f.exact_ker hf).1.range

variable [SemTensor C] [TensorRightExact C]

theorem Mor.ker_tensor_epic {f : Mor X X'} {g : Mor Y Y'}
    (hf : f.Epic) (hg : g.Epic) :
    (f ⊗ₐ g).ker = f.ker.tensor ⊤ ⊔ (⊤ : Sb X).tensor g.ker := by
  have a : (f ▷ₐ Y).ker = f.ker.tensor ⊤ := by
    rw [Sb.tensor_top]
    exact ((tRight_rightExact Y).sub_ker_of_epic hf).symm
  have b : (X' ◁ₐ g).ker = (⊤ : Sb X').tensor g.ker := by
    rw [Sb.top_tensor]
    exact ((tLeft_rightExact X').sub_ker_of_epic hg).symm
  have e : (f ▷ₐ Y).push ((⊤ : Sb X).tensor g.ker) = (X' ◁ₐ g).ker := by
    rw [b, Sb.push_tensor, Mor.push_top, hf.range]
    simp
  rw [← wr_seq_wl f g, Mor.ker_seq, ← e, Mor.pull_push, a, sup_comm]

theorem Sb.ker_proj_tensor (U : Sb X) (V : Sb Y) :
    (U.proj ⊗ₐ V.proj).ker = U.tensor ⊤ ⊔ (⊤ : Sb X).tensor V := by
  rw [Mor.ker_tensor_epic U.proj_epic V.proj_epic, Sb.ker_proj, Sb.ker_proj]

/-- Test containment in a sum of rectangles arranged as a downset.
Left intervals increasing `A i`, right intervals decreasing `B i`.
The hypothesis `flat` holds e.g. if right tensor by any quotient
of the second chain is exact. -/
theorem Sb.tensor_staircase_le {A : ℕ → Sb X} {B : ℕ → Sb Y} {m : ℕ}
    (ha : Monotone A) (hb : Antitone B) (base : A 0 = ⊥) (full : A m = ⊤)
    (flat : ∀ i < m, ((A (i + 1)).incl ▷ₐ (B i).quot).Monic)
    {S Z : Sb (X ⊗ₒ Y)}
    (rect : ∀ i < m, (A (i + 1)).tensor (B i) ≤ S)
    (test : ∀ i < m, Z ≤ ((A i).proj ⊗ₐ (B i).proj).ker) :
    Z ≤ S := by
  refine staircase_le (X := fun i => (A i).tensor (⊤ : Sb Y))
    (Y := fun i => (⊤ : Sb X).tensor (B i))
    (fun _ _ h => tensor_mono (ha h) le_rfl)
    (fun _ _ h => tensor_mono le_rfl (hb h))
    (by simp [base]) (m := m) (by simp [full]) ?_ ?_
  · intro i hi
    rw [← ker_proj_tensor]
    exact test i hi
  · intro i hi
    rw [tensor_top, top_tensor, ← tensor_eq_inf_of_monic _ _ (flat i hi)]
    exact rect i hi

end OAI.NumberTheory.Langlands
