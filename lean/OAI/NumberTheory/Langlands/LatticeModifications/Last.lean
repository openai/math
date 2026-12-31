module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.RecutWheel
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-! # Wheel of a one-leg rotation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

lemma next_rest {n m : ℕ} (enm : n=m)
    (e : Fin n → Fin m) (k : Fin n → ℤ)
    (ek : ∀ i, ((e i).val = 0 ∧ i.val+1=n ∧ k i=1) ∨
      ((e i).val = i.val+1 ∧ k i=0))
    (i : Fin n) : e (rest i) = rest (e i) ∧
      k i + wrap i = wrap (e i) + k (rest i) := by
  have r : (rest i).val = if i.val = 0 then n-1 else i.val-1 := rfl
  have r' : (rest (e i)).val = if (e i).val = 0 then m-1 else (e i).val-1 := rfl
  rw [Fin.ext_iff]
  have := ek i
  have := ek (rest i)
  unfold wrap
  split_ifs at * <;> omega

end OAI.NumberTheory.Langlands.LatticeModifications.Profile

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Arrangement.idxOf_eq {n} {E Leg} [DecidableEq Leg] (a : Arrangement n E Leg) (j : Leg) :
    a.order.idxOf j = (a.legEquiv.symm j).val := by
  obtain ⟨i,rfl⟩ := a.legEquiv.surjective j
  rw [a.legEquiv.symm_apply_apply,a.legEquiv_apply,List.get_idxOf a.nodup];rfl

namespace FieldSetup.QuakeShape

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {θ : Equiv.Perm S.Emb}
  {z : S.Leg} {a b : S.QuakeShape} {s t : Bool}

open Classical

abbrev legMate (a : S.QuakeShape) (s) (b : S.QuakeShape) (t) : (a.profile s).Leg ≃ (b.profile t).Leg :=
  (a.arr s).legEquiv.trans (b.arr t).legEquiv.symm

lemma legMate_name (i : S.Leg) :
    legMate a s b t ((a.arr s).legEquiv.symm i) = (b.arr t).legEquiv.symm i := by
  simp [legMate]

def lap (a : S.QuakeShape) (s) (z : S.Leg) (i : (a.profile s).Leg) : ℤ :=
  if (a.arr s).legEquiv i = z then 1 else 0

namespace Rotate

variable (h : Rotate θ z a s b t)

include h in
set_option linter.unusedSectionVars false in
lemma pos : 0 < (a.profile s).word.length :=
  ((a.arr s).legEquiv.symm z).pos

include h in
lemma next (i : (a.profile s).Leg) :
    legMate a s b t (Profile.rest i) = Profile.rest (legMate a s b t i) ∧
    lap a s z i + Profile.wrap i =
      Profile.wrap (legMate a s b t i) + lap a s z (Profile.rest i) := by
  apply Profile.next_rest (Fin.equiv_iff_eq.mp ⟨legMate a s b t⟩)
  intro j
  obtain ⟨j,rfl⟩ := (a.arr s).legEquiv.symm.surjective j
  obtain ⟨m,ea,eb⟩ := h.order
  change (a.arr s).order = _ at ea
  change (b.arr t).order = _ at eb
  rw [legMate_name,lap,(a.arr s).legEquiv.apply_symm_apply,
    ← Arrangement.idxOf_eq,← Arrangement.idxOf_eq,(a.arr s).length_profile,ea,eb]
  split
  · rename_i e; subst j
    have hz : z ∉ m := (List.nodup_cons.mp (eb ▸ (b.arr t).nodup)).1
    simp [List.idxOf_append_of_notMem hz]
  · rename_i e
    have hj : j ∈ m := (List.mem_cons.mp (eb ▸ (b.arr t).mem j)).resolve_left e
    simp [List.idxOf_append_of_mem hj,List.idxOf_cons,show (z == j) = false by simp [Ne.symm e]]

abbrev wheel (h : Rotate θ z a s b t) : (a.profile s).Wheel θ where
  word := (b.profile t).word
  e := legMate a s b t
  k := lap a s z
  e_rest i := (h.next i).1
  cocycle i := (h.next i).2
  step i := by
    obtain ⟨j,rfl⟩ := (a.arr s).legEquiv.symm.surjective i
    rw [legMate_name,lap,(b.arr t).word_get,(a.arr s).word_get,
      (a.arr s).legEquiv.apply_symm_apply,(b.arr t).legEquiv.apply_symm_apply]
    split
    · rename_i e; subst j
      rw [zpow_one]; exact h.step_i
    · rename_i e
      rw [zpow_zero]
      exact h.step_leg j e

end Rotate
end FieldSetup.QuakeShape
end OAI.NumberTheory.Langlands.LatticeModifications
