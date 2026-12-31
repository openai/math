module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Transition blocks across an edge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (x : Step n E) (e : E)

def blockPred : Bool → Fin n → Prop
  | true => x.High e
  | false => fun i => ¬ x.High e i

instance (hi : Bool) (i : Fin n) : Decidable (x.blockPred e hi i) := by
  cases hi <;> unfold blockPred <;> infer_instance

abbrev BlockIdx (hi : Bool) : Type := {i // x.blockPred e hi i}

def block (hi : Bool) (X : MatFamily n E R) :
    Matrix (x.BlockIdx e hi) (x.BlockIdx e hi) R :=
  (X e).submatrix Subtype.val Subtype.val

lemma block_map (hi : Bool) (X : MatFamily n E R) (f : R →+* S) :
    x.block e hi (MatFamily.map f X) = f.mapMatrix (x.block e hi X) := rfl

lemma block_one (hi : Bool) : x.block e hi (1 : MatFamily n E R) = 1 :=
  Matrix.submatrix_one _ Subtype.val_injective

lemma block_smul (hi : Bool) (X : MatFamily n E R) (r : R) :
    x.block e hi (r • X) = r • x.block e hi X := rfl

variable {x} {X Y X' Y' : MatFamily n E R} {α : R}

lemma Across.dvd_src (h : x.Across α X Y) {i j} (hi : x.High e i) (hj : ¬ x.High e j) :
    α ∣ X e i j := by
  exact ⟨_, by simpa [hi, hj] using ((across_iff_entries _).mp h e i j).1.symm⟩

lemma Across.dvd_dst (h : x.Across α X Y) {i j} (hi : ¬ x.High e i) (hj : x.High e j) :
    α ∣ Y e i j := by
  exact ⟨_, by simpa [hi, hj] using ((across_iff_entries _).mp h e i j).2.symm⟩

lemma Across.block_eq (h : x.Across α X Y) (hi : Bool) : x.block e hi X = x.block e hi Y := by
  cases hi <;> ext ⟨i, hi⟩ ⟨j, hj⟩ <;> change X e i j = Y e i j
  · simpa [show ¬ x.High e i from hi, show ¬ x.High e j from hj] using
      ((across_iff_entries _).mp h e i j).1.symm
  · simpa [show x.High e i from hi, show x.High e j from hj] using
      ((across_iff_entries _).mp h e i j).2

lemma Across.det_zero (h : x.Across 0 X Y) :
    (X e).det = (x.block e true X).det * (x.block e false X).det :=
  Matrix.twoBlockTriangular_det' (X e) (x.High e) fun _ hi _ hj =>
    zero_dvd_iff.mp (h.dvd_src e hi hj)

lemma Across.block_mul (h : x.Across 0 X Y) (h' : x.Across 0 X' Y') (hi : Bool) :
    x.block e hi (X * X') = x.block e hi X * x.block e hi X' := by
  ext i j
  change (X e * X' e) i.val j.val = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro k hk
  replace hk : ¬ x.blockPred e hi k := fun h => hk ⟨⟨k, h⟩, rfl⟩
  cases hi
  · have : x.High e k := not_not.mp hk
    rw [zero_dvd_iff.mp (h'.dvd_src e this j.property), mul_zero]
  · rw [zero_dvd_iff.mp (h.dvd_src e i.property hk), zero_mul]

lemma Across.map_zero (h : x.Across α X Y) {f : R →+* S} (hf : f α = 0) :
    x.Across 0 (MatFamily.map f X) (MatFamily.map f Y) :=
  hf ▸ h.map f

lemma Across.map_det (h : x.Across α X Y) {f : R →+* S} (hf : f α = 0) :
    f (X e).det = f (x.block e true X).det * f (x.block e false X).det := by
  simp only [f.map_det]
  exact (h.map_zero hf).det_zero e

lemma Across.map_block_mul (h : x.Across α X Y) (h' : x.Across α X' Y')
    {f : R →+* S} (hf : f α = 0) (hi : Bool) :
    f.mapMatrix (x.block e hi (X * X')) =
      f.mapMatrix (x.block e hi X) * f.mapMatrix (x.block e hi X') := by
  rw [← block_map, map_mul]
  exact (h.map_zero hf).block_mul e (h'.map_zero hf) hi

def zeroIdx (x : Step n E) : Fin n := ⟨0, x.rank_pos.trans_le x.rank_le⟩

lemma blockPred_down_iff (i : Fin n) :
    x.blockPred e x.down i ↔ e = x.factor ∧ i.val < x.rank := by
  cases h : x.down <;> simp [blockPred, High, h]

lemma blockPred_one (hx : x.rank = 1) (i : Fin n) :
    x.blockPred x.factor x.down i ↔ i = x.zeroIdx := by
  simp [blockPred_down_iff, hx, zeroIdx, Fin.ext_iff]

lemma det_block_one (hx : x.rank = 1) :
    (x.block x.factor x.down X).det = X x.factor x.zeroIdx x.zeroIdx := by
  let : Unique (x.BlockIdx x.factor x.down) :=
    ⟨⟨⟨x.zeroIdx, (blockPred_one hx _).mpr rfl⟩⟩,
      fun i => Subtype.ext ((blockPred_one hx _).mp i.property)⟩
  exact Matrix.det_unique _

lemma det_shrink (x : Step n E) (α : R) (e : E) :
    (x.shrink α e).det = α ^ Fintype.card (x.BlockIdx e true) := by
  rw [shrink, Matrix.det_diagonal,
      ← Fintype.prod_subtype_mul_prod_subtype (x.High e)]
  rw [Finset.prod_eq_one (f := fun i : {i // ¬ x.High e i} =>
      if x.High e i.val then α else 1) (fun i _ => ite_eq_right i.property), mul_one]
  convert Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    (f := fun i : {i // x.High e i} => if x.High e i.val then α else 1)
    (g := fun _ => α) rfl (fun i _ => ite_eq_left i.property)
  rw [Finset.prod_const, Finset.card_univ]
  rfl

variable {e} (f : R →+* S)

open Gauge (matrix)

lemma Across.map_det_block_mul (h : x.Across α X Y) (h' : x.Across α X' Y')
    {f : R →+* S} (hf : f α = 0) (e : E) (hi : Bool) :
    f (x.block e hi (X * X')).det = f (x.block e hi X).det * f (x.block e hi X').det := by
  simp only [f.map_det, h.map_block_mul e h' hf, Matrix.det_mul]

namespace Edge

def toBlock (hf : f α = 0) (e : E) (hi : Bool) :
    x.Edge α →* Matrix (x.BlockIdx e hi) (x.BlockIdx e hi) S where
  toFun u := f.mapMatrix (x.block e hi (matrix u.src))
  map_one' := by rw [map_one, map_one, block_one, map_one]
  map_mul' u v := by
    rw [map_mul, map_mul]
    exact u.across.map_block_mul e v.across hf hi

lemma isUnit_det_block (u : x.Edge α) {f : R →+* S} (hf : f α = 0) (e : E) (hi : Bool) :
    IsUnit (f (x.block e hi (matrix u.src)).det) := by
  rw [f.map_det]
  exact (Group.isUnit u).map (Matrix.detMonoidHom.comp (toBlock f hf e hi))

end Edge

end OAI.NumberTheory.Langlands.LatticeModifications.Step
