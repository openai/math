module
-- OAI.NumberTheory.EllipticRank: trim to disclosure lemma.

public import OAI.NumberTheory.RankCircuits.Ramp.Screen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {E : EC.Env} {I B : Obj.{0}}
variable (x : Packet E ⟶ᵢ I ⟶ᵢ B) (f : I ⟶ᵢ ℝˢ)

@[internal] def wouldShow : IPred I := ★(fun j => 0 ≤ f j)
@[internal] def neverShow : IPred I := ★(fun j => ¬ 0 ≤ f j)

theorem would_never : hSame x (Leaf.joint (face x (wouldShow f)) (face x (neverShow f))) := by
  standardize
  let e := Equiv.piEquivPiSubtypeProd (fun j => 0 ≤ f j) (fun _ => B)
  exact ⟨fun _ _ h => e.injective h, fun _ _ h => congrArg e h⟩

theorem would_never_indep [a : HFinite I] [b : HFinite B] [c : Nonempty B] (w : hUniform x) :
    hIndep (face x (wouldShow f)) (face x (neverShow f)) := by
  standardize with a b c w
  exact Indep.of_uniform (w.comp (Uniform.equiv
    (Equiv.piEquivPiSubtypeProd (fun j => 0 ≤ f j) (fun _ => B))))

@[internal] def heated : I ⟶ᵢ ℝˢ := ★[b:=W+cutoff](fun j => if 0 ≤ f j then b else f j)

@[internal] def maxHeat (I : Obj.{0}) : I ⟶ᵢ ℝˢ := ★[b:=W+cutoff](fun _ => b)

theorem would_reveals (n : ℕˢ) :
    hSame (face x (wouldShow f)) (face x (screen (heated f) n)) := by
  apply same_screen
  have b := stamp_bounds n
  standardize with b
  intro p q
  beta_reduce
  constructor
  · intro h j k
    split at k
    · exact congrFun h ⟨j,by assumption⟩
    · exact False.elim (by rename_i fail; exact fail (b.1.trans k))
  · exact fun h => funext fun j => h j (by rw [ite_eq_left j.prop]; exact b.2)

theorem max_reveals (n : ℕˢ) : hSame x (face x (screen (maxHeat I) n)) := by
  apply same_screen
  have b := stamp_bounds n
  standardize with b
  exact fun _ _ => ⟨fun h j _ => congrFun h j,fun h => funext (fun j => h j b.2)⟩

theorem heated_split [a : HFinite I] (B : Obj.{0}) :
    screenCost B f (heated f) + screenCost B (heated f) (maxHeat I)
      = screenCost B f (maxHeat I) := by
  standardize with a
  simp only [FMeasure.eval_count,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem temp_maxHeat (j : I) : temp (maxHeat I j) = gain :=
  temp_full (by standardize; exact le_rfl)

theorem heated_yes {j : I} (h : 0 ≤ f j) : temp (heated f j) = gain :=
  temp_full (by standardize with h; simp [h])

theorem heated_no {j : I} (h : ¬ 0 ≤ f j) : heated f j = f j := by
  standardize with h; simp [h]

end OAI.NumberTheory.RankCircuits.Ramp
