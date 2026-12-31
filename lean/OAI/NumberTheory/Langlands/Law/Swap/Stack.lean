module

public import OAI.NumberTheory.Langlands.Twin
public import OAI.NumberTheory.Langlands.Law.Swap.Bus

/-! # Rows of stack; PP for stacking -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac

variable {A : Ac.{0}} {H X : A} {I : Type} [Fintype I]

namespace Twin

def row (X : A) (i : I) :
    Mor (copies Bool (copies I X)) (copies Bool X) :=
  bipro.map (fun _ => bipro.proj _ i)

theorem grid_row (i : I) :
    (grid I X).hom ≫ₐ row X i = bipro.proj _ i := by
  refine bipro.ext_in fun s => ?_
  rw [row,Mor.seq_assoc,bipro.map_proj, ← Mor.seq_assoc,grid_proj,bipro.map_proj]

theorem le_stack [Abel A] (J : I → Twin X) (W : Twin (copies I X)) :
    W ≤ stack J ↔ ∀ i, W ≤ (row X i).pull (J i) := by
  rw [stack,IsoA.push_eq_pull, ← Mor.push_le_iff, Sb.le_prodPi_iff]
  apply forall_congr'
  intro i
  rw [← grid_row, ← Mor.seq_push, IsoA.inv_hom_seq, Mor.push_le_iff]

end Twin

variable [Abel A] [QLinear A] {S : Syntax H}

namespace Syntax

theorem Sees.top (a : Bus H X) : S.Sees a ⊤ := by
  simpa using (Sees.bot (S := S) a).pull a 0 (fun _ _ => by simpa using S.zero)

theorem Sees.meet {a : Bus H X} (F : I → Sb X)
    (h : ∀ i, S.Sees a (F i)) {U}
    (e : ∀ W, W ≤ U ↔ ∀ i, W ≤ F i) : S.Sees a U := by
  classical
  have t (s : Finset I) : S.Sees a (s.inf F) := by
    induction s using Finset.induction_on with
    | empty => exact Sees.top _
    | @insert i s _ ih => rw [Finset.inf_insert]; exact (h i).inf ih
  have : U = Finset.univ.inf F :=
    eq_of_forall_le_iff (fun W => by simp [e])
  rw [this]
  exact t _

open Bus

theorem writes_wire (S : Syntax H) (a : Bus H X) (i j : a.cell) :
    S.writes (a.pin i ≫ₐ a.tap j) := by
  simp [pin,tap]
  by_cases h : i = j
  · rw [h,bipro.incl_proj]; exact S.one
  · rw [bipro.incl_proj_ne _ h]; exact S.zero

theorem sees_stack_flat (J : I → Twin H) (h : ∀ i, S.reads (J i)) :
    S.Sees ((flat I H).many Bool) (Twin.stack J) := by
  refine Sees.meet _ (fun i => ?_) (Twin.le_stack J)
  apply ((sees_flat _).mpr (h i)).pull
  rintro s ⟨t,j⟩
  rw [many_pin,flat_tap,Twin.row,bipro.map_proj,Mor.seq_assoc]
  by_cases e : t = s
  · subst t
    simpa [flat_tap] using writes_wire S (flat I H) j i
  · simpa [bipro.incl_proj_ne_seq _ e] using S.zero

theorem sees_stack (a : Bus H X) (J : I → Twin X)
    (h : ∀ i, S.Sees (a.many Bool) (J i)) :
    S.Sees ((a.many I).many Bool) (Twin.stack J) := by
  refine Sees.meet _ (fun i => ?_) (Twin.le_stack J)
  apply (h i).pull
  rintro ⟨s,j⟩ ⟨t,c⟩
  rw [many_pin,many_tap,Twin.row, ← Mor.seq_assoc (bipro.map _),bipro.map_proj]
  by_cases e : t = s
  · subst t
    simpa using (show S.writes ((a.many I).pin c ≫ₐ bipro.proj _ i ≫ₐ a.tap j) by
      rw [← many_tap]; exact S.writes_wire _ _ _)
  · simpa [bipro.incl_proj_ne_seq _ e] using S.zero

end Syntax
end OAI.NumberTheory.Langlands.Law.Swap
