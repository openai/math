module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.PositivePrimitives

/-!
# Product laws

Partly adapted from Schanuel.Growth (especially Pi).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators

open LimitStates Filter Function

variable {ι : Type} [Digit] {S : Scale ι} (T : LabelOperators S)
variable {X Y Z W : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
  [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [S.Narrow Z]
  [∀ i, Alphabet (W i)] [∀ i, AddCommGroup (W i)] [S.Narrow W]
variable {a a' : T.Obj X} {b b' : T.Obj Y} {c : T.Obj Z}
variable {f g : ∀ i, X i →+ Y i}

theorem back_pack (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i →+ W i)
    (b : T.Obj Y) (d : T.Obj W) :
    T.back (fun i => (f i).prodMap (g i)) (T.pack b d) = T.pack (T.back f b) (T.back g d) :=
  eq_of_forall_ge_iff fun _ => by
    rw [T.back_le_iff, T.arrow_to_pack, T.pack_le, T.arrow_back_iff, T.arrow_back_iff]
    rfl

theorem forward_pack (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i →+ W i)
    (a : T.Obj X) (c : T.Obj Z) :
    T.forward (fun i => (f i).prodMap (g i)) (T.pack a c) =
      T.pack (T.forward f a) (T.forward g c) := by
  apply eq_of_forall_le_iff
  intro d
  rw [T.le_forward_iff, T.arrow_from_pack, T.le_pack, T.arrow_forward_iff, T.arrow_forward_iff]
  apply and_congr <;> apply iff_of_eq <;> congr 1 <;> funext i <;>
    apply AddMonoidHom.ext <;> intro p <;> simp

variable {J : Type} [Finite J] {V U : J → ι → Type}
variable [∀ j i, Alphabet (V j i)] [∀ j i, AddCommGroup (V j i)] [∀ j, S.Narrow (V j)]
variable [∀ j i, Alphabet (U j i)] [∀ j i, AddCommGroup (U j i)] [∀ j, S.Narrow (U j)]
variable {x : ∀ j, T.Obj (V j)} {y : ∀ j, T.Obj (U j)}

theorem arrow_to_packPi {f : ∀ i, X i →+ ∀ j, V j i} :
    T.Map f a (T.packPi x) ↔
      ∀ j, T.Map (fun i => (Pi.evalAddMonoidHom _ j).comp (f i)) a (x j) := by
  classical
  let := Fintype.ofFinite J
  refine ⟨fun h j => (T.arrow_eval x j).comp h, fun h => ?_⟩
  have H := Map.sum (s := Finset.univ) (fun j _ => (T.arrow_single x j).comp (h j))
  apply H.congr
  intro i
  apply AddMonoidHom.ext
  intro p
  rw [Finset.sum_apply, AddMonoidHom.finsetSum_apply]
  exact Finset.univ_sum_single (f i p)

theorem arrow_from_packPi [DecidableEq J] {f : ∀ i, (∀ j, V j i) →+ X i} :
    T.Map f (T.packPi x) a ↔
      ∀ j, T.Map (fun i => (f i).comp (AddMonoidHom.single _ j)) (x j) a := by
  let := Fintype.ofFinite J
  refine ⟨fun h j => h.comp (T.arrow_single x j), fun h => ?_⟩
  have H := Map.sum (s := Finset.univ) (fun j _ => (h j).comp (T.arrow_eval x j))
  apply H.congr
  intro i
  apply AddMonoidHom.ext
  intro p
  rw [Finset.sum_apply, AddMonoidHom.finsetSum_apply]
  change ∑ j, f i (Pi.single j (p j)) = _
  rw [← map_sum, Finset.univ_sum_single]

theorem arrow_piMap_iff {f : ∀ j i, V j i →+ U j i} :
    T.Map (fun i => AddMonoidHom.piMap (fun j => f j i)) (T.packPi x) (T.packPi y) ↔
      ∀ j, T.Map (f j) (x j) (y j) := by
  classical
  rw [T.arrow_to_packPi]
  refine ⟨fun h j => ((h j).comp (T.arrow_single x j)).congr ?_,
    fun h j => (h j).comp (T.arrow_eval x j)⟩
  intro i
  apply AddMonoidHom.ext
  intro p
  exact congrArg (f j i) (by simp)

theorem packPi_le {a : T.Obj (fun i => ∀ j, V j i)} :
    T.packPi x ≤ a ↔ ∀ j, T.Map (fun _ => Pi.evalAddMonoidHom _ j) a (x j) :=
  T.arrow_id_iff.symm.trans T.arrow_to_packPi

theorem le_packPi [DecidableEq J] {a : T.Obj (fun i => ∀ j, V j i)} :
    a ≤ T.packPi x ↔ ∀ j, T.Map (fun i => AddMonoidHom.single (fun j => V j i) j) (x j) a :=
  T.arrow_id_iff.symm.trans T.arrow_from_packPi

theorem back_packPi (f : ∀ j i, V j i →+ U j i) (y : ∀ j, T.Obj (U j)) :
    T.back (fun i => AddMonoidHom.piMap (fun j => f j i)) (T.packPi y) =
      T.packPi (fun j => T.back (f j) (y j)) :=
  eq_of_forall_ge_iff fun _ => by
    rw [T.back_le_iff, T.arrow_to_packPi, T.packPi_le]
    exact forall_congr' fun _ => by rw [T.arrow_back_iff]; rfl

theorem forward_packPi (f : ∀ j i, V j i →+ U j i) (x : ∀ j, T.Obj (V j)) :
    T.forward (fun i => AddMonoidHom.piMap (fun j => f j i)) (T.packPi x) =
      T.packPi (fun j => T.forward (f j) (x j)) := by
  classical
  apply eq_of_forall_le_iff
  intro d
  rw [T.le_forward_iff, T.arrow_from_packPi, T.le_packPi]
  apply forall_congr'
  intro j
  rw [T.arrow_forward_iff]
  apply iff_of_eq
  congr 1
  funext i
  apply AddMonoidHom.ext
  intro p
  funext k
  change f k i ((Pi.single j p : ∀ l, V l i) k) = (Pi.single j (f j i p) : ∀ l, U l i) k
  by_cases h : k = j
  · subst k; simp
  · simp [h]

end OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators
