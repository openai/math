module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicLevels
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge

/-! # Diagonal and permutation matrices for mosaic templates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} {A B : Type} [CommRing A] [CommRing B]

abbrev Mat (n : ℕ) (A : Type) [CommRing A] := (Matrix (Fin n) (Fin n) A)ˣ

abbrev send (f : A →+* B) : Mat n A →* Mat n B :=
  Units.map f.mapMatrix.toMonoidHom

@[simps]
def dial (z : Aˣ) (d : Fin n → ℤ) : Mat n A where
  val := Matrix.diagonal fun j => (z ^ (d j)).val
  inv := Matrix.diagonal fun j => ((z ^ (d j))⁻¹).val
  val_inv := by simp
  inv_val := by simp

lemma dial_zero (z : Aˣ) : dial (n := n) z (fun _ => 0) = 1 := Units.ext (by simp)

lemma dial_comm (z : Aˣ) (q : ℤ) (x : Mat n A) :
    x * dial z (fun _ => q) = dial z (fun _ => q) * x := by
  ext
  simp [mul_comm]

lemma dial_map (f : A →+* B) (z : Aˣ) (d : Fin n → ℤ) :
    send f (dial z d) = dial (Units.map f.toMonoidHom z) d := by
  ext i j
  simp [send,RingHom.mapMatrix_apply,Matrix.diagonal_apply,← map_zpow]
  split <;> simp


def wall (π : Equiv.Perm (Fin n)) : Mat n A where
  val := Matrix.of fun i j => if π i = j then 1 else 0
  inv := Matrix.of fun i j => if π.symm i = j then 1 else 0
  val_inv := by
    ext
    simp only [Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul]
    simp [Matrix.one_apply]
  inv_val := by
    ext
    simp only [Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul]
    simp [Matrix.one_apply]

lemma wall_map (f : A →+* B) (π : Equiv.Perm (Fin n)) :
    send f (wall π) = wall π := by
  ext i j
  change f ((wall π).val i j) = _
  simp [wall,apply_ite f]

variable (a : Mosaic w) (l : a.Levels) (i : Fin w.length)

lemma exists_perm : ∃ π : Equiv.Perm (Fin n),
    ∀ j, ((π j).val < (w.get i).rank ↔ j ∈ (a.idxs l i).val) := by
  have h := (a.idxs l i).property
  obtain ⟨j,e⟩ := Finset.card_eq_one.mp (h.trans (a.rank i))
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) a.two_le)⟩
  let π := Equiv.swap j 0
  have hπ : π j = 0 := Equiv.swap_apply_left ..
  refine ⟨π,fun k => ?_⟩
  rw [e,a.rank,Finset.mem_singleton,← π.injective.eq_iff,hπ]
  exact ⟨fun h => Fin.ext (Nat.lt_one_iff.mp h),fun h => by simp [h]⟩

def perm (l : a.Levels) (i : Fin w.length) : Equiv.Perm (Fin n) := (exists_perm a l i).choose


lemma perm_lt (j) : (a.perm l i j).val < (w.get i).rank ↔ j ∈ (a.idxs l i).val :=
  (exists_perm a l i).choose_spec j

lemma wall_dial (z : Aˣ) {d} (h : (a.idxs l).Exponents d) (e : E) :
    dial z (d i.castSucc e) * wall (perm a l i) * (w.get i).diag z e =
      dial z (d i.succ e) * wall (perm a l i) := by
  classical
  ext j k
  rw [Units.val_mul, ← Gauge.matrix_apply ((w.get i).diag z), Step.matrix_diag]
  simp only [Matrix.mul_diagonal,Units.val_mul,dial,Matrix.diagonal_mul,wall,Matrix.of_apply]
  by_cases he : a.perm l i j = k
  · subst k
    simp only [ite_eq_left, h.succ, perm_lt, eq_comm (a := e), Step.delta]
    split_ifs <;> simp [zpow_add]
  · simp [he]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

