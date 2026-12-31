module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Worn

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {i : I} {J : I → Type} {m : I → Marker}


abbrev Placing (a : Batch M.N) (J : I → Type) := ∀ i, Row a i (J i)

def worth {a : Batch M.N} (d : Placing a J) (i) (j) :=
  (M.bench i).rank ((a i).term (d i j)).aux

lemma post_worth {a : Batch M.N} (d : Placing a J) {E X : M.N i} (r : (M.bench i).rank E = 1)
    {g j} (q : Posture ((a i).term (d i j)) g (E ⊗ₒ X)) :
    (M.bench i).rank X = worth d i j := by
  simpa only [Bench.rank_tensor,r,one_mul,worth] using
    Bench.rank_eq _ ((M.bench i).F.iso q.aux)

lemma worth_total [∀ i, Fintype (J i)] {a : Batch M.N} (d : Placing a J) (i) :
    ∑ j, worth d i j = weight M a i :=
  (d i).sum_comp (fun j => (M.bench i).rank ((a i).term j).aux)

theorem weigh [∀ i, Fintype (J i)] {a : Sheet M.N D} (ha : Marked s m a) (d : Placing a.box J)
    {T : ∀ i, (p i).C}
    (cert : ∀ i, J i → ℝ → ℝ → Prop)
    (annual : ∀ᶠ i in s.U.f, ∀ w c : J i → ℝ, (∀ j, cert i j (w j) (c j)) →
      (p i).ν (T i) = ∑ j, w j * c j)
    (pick : ∀ u : Pick s.U J, ∃ C : ∀ i, (p i).C, Small s p m C ∧
      ∀ᶠ i in s.U.f, ∀ h, cert i (u.at h) (worth d i (u.at h)) ((p i).ν (C i))) :
    Thin s p T := by
  refine assay (worth d) (fun i j => cert i j (worth d i j)) (fun _ _ => Bench.rank_nonneg ..) ?_ ?_
  · filter_upwards [annual] with i h
    exact h (worth d i)
  · intro u
    obtain ⟨C,t,k⟩ := pick u
    refine ⟨_,k,?_⟩
    simp only [worth_total]
    exact paid (s.unit_pos m) (weight_nonneg _ _) ha.mass t

lemma held_slot {a : Sheet M.N D} (adj : s.Adjusted) (ha : Marked s m a)
    (R : Receipts M a.box) (d : Placing a.box J) (u : Pick s.U J) :
    ∃ A r, Worn s a.tag.width m A ∧ (Receipts.Valid s.U R → Auth s A r) ∧
      ∀ᶠ i in s.U.f, ∀ h, Slot R i (d i (u.at h)) (A i) (r i) :=
  slot adj ha R (u.map _)


end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
