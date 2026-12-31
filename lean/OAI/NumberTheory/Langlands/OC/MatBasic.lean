module

public import OAI.NumberTheory.Langlands.OC.Admission
import Mathlib.Data.Fintype.BigOperators

/-!
Matrix algebra at coordinate scale. Composition sequenced left to right.
In particular tensor and transport by structural permutations.
-/

public section

namespace OAI.NumberTheory.Langlands.OC

variable {s : Scale} {R S : Type} {X Y Z W A B C : Space s}

namespace Mat

section Seq

variable [Semiring R]

@[simp]
theorem id_seq (f : Mat X Y R) : (id X).seq f = f := by
  classical
  funext i
  rw [seq_apply, id_apply, Matrix.mul_one]

@[simp]
theorem seq_id (f : Mat X Y R) : f.seq (id Y) = f := by
  classical
  funext i
  rw [seq_apply, id_apply, Matrix.one_mul]

theorem seq_assoc (f : Mat X Y R) (g : Mat Y Z R) (h : Mat Z W R) :
    (f.seq g).seq h = f.seq (g.seq h) := by
  funext i
  exact (Matrix.mul_assoc ..).symm

@[simp]
theorem zero_seq (g : Mat Y Z R) : seq (0 : Mat X Y R) g = 0 := by
  funext i
  exact Matrix.mul_zero _

@[simp]
theorem seq_zero (f : Mat X Y R) : f.seq (0 : Mat Y Z R) = 0 := by
  funext i
  exact Matrix.zero_mul _

theorem add_seq (f g : Mat X Y R) (h : Mat Y Z R) :
    seq (f + g) h = f.seq h + g.seq h := by
  funext i
  exact Matrix.mul_add ..

theorem seq_add (f : Mat X Y R) (g h : Mat Y Z R) :
    f.seq (g + h) = f.seq g + f.seq h := by
  funext i
  exact Matrix.add_mul ..

end Seq

@[simp]
theorem neg_seq [Ring R] (f : Mat X Y R) (g : Mat Y Z R) :
    seq (-f) g = -(f.seq g) := by
  funext i
  exact Matrix.mul_neg ..

@[simp]
theorem seq_neg [Ring R] (f : Mat X Y R) (g : Mat Y Z R) :
    f.seq (-g) = -(f.seq g) := by
  funext i
  exact Matrix.neg_mul ..

@[simp]
theorem transpose_transpose (f : Mat X Y R) : f.transpose.transpose = f := rfl

@[simp]
theorem transpose_id [Zero R] [One R] (X : Space s) :
    (id (R := R) X).transpose = id X := by
  classical
  funext i
  simp only [transpose_apply, id_apply, Matrix.transpose_one]

theorem transpose_seq [CommSemiring R] (f : Mat X Y R) (g : Mat Y Z R) :
    (f.seq g).transpose = g.transpose.seq f.transpose := by
  funext i
  exact Matrix.transpose_mul ..

theorem transpose_tensor [Mul R] (f : Mat X Y R) (g : Mat A B R) :
    (f.tensor g).transpose = f.transpose.tensor g.transpose := rfl

section Tensor

variable [CommSemiring R]

theorem zero_tensor (g : Mat A B R) : tensor (0 : Mat X Y R) g = 0 :=
  Mat.ext fun _ _ _ => zero_mul _

theorem tensor_zero (f : Mat X Y R) : f.tensor (0 : Mat A B R) = 0 :=
  Mat.ext fun _ _ _ => mul_zero _

theorem add_tensor (f g : Mat X Y R) (h : Mat A B R) :
    tensor (f + g) h = f.tensor h + g.tensor h :=
  Mat.ext fun _ _ _ => add_mul ..

theorem tensor_add (f : Mat X Y R) (g h : Mat A B R) :
    f.tensor (g + h) = f.tensor g + f.tensor h :=
  Mat.ext fun _ _ _ => mul_add ..

theorem tensor_seq (f : Mat X Y R) (g : Mat A B R) (h : Mat Y Z R) (k : Mat B C R) :
    (f.tensor g).seq (h.tensor k) = (f.seq h).tensor (g.seq k) := by
  refine Mat.ext fun i y x => ?_
  simp only [seq_apply, tensor_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

end Tensor

section Fn

variable [Semiring R]

theorem ofFn_seq_apply (f : ∀ i, X.basis i → Y.basis i) (g : Mat Y Z R) (i z x) :
    ((ofFn f).seq g) i z x = g i z (f i x) := by
  classical
  simp [seq_apply, Matrix.mul_apply, ofFn_apply]

theorem seq_ofFn_transpose_apply (f : Mat X Y R)
    (g : ∀ i, Z.basis i → Y.basis i) (i z x) :
    f.seq (ofFn g).transpose i z x = f i (g i z) x := by
  classical
  simp [seq_apply, Matrix.mul_apply, transpose_apply, ofFn_apply]

theorem ofFn_seq (f : ∀ i, X.basis i → Y.basis i) (g : ∀ i, Y.basis i → Z.basis i) :
    (ofFn (R := R) f).seq (ofFn g) = ofFn (fun i => g i ∘ f i) := by
  refine Mat.ext fun _ _ _ => ?_
  rw [ofFn_seq_apply, ofFn_apply, ofFn_apply]
  rfl

theorem ofFn_tensor (f : ∀ i, X.basis i → Y.basis i) (g : ∀ i, A.basis i → B.basis i) :
    (ofFn (R := R) f).tensor (ofFn g) = ofFn (fun i => Prod.map (f i) (g i)) := by
  refine Mat.ext fun i ⟨y,b⟩ ⟨x,a⟩ => ?_
  classical
  simp only [tensor_apply, ofFn_apply]
  rw [ite_mul, one_mul, zero_mul, ← ite_and]
  congr 1
  exact (Prod.mk.injEq ..).symm

@[simp]
theorem id_tensor (X A : Space s) :
    (id (R := R) X).tensor (id A) = id (X.tensor A) :=
  ofFn_tensor ..

theorem ofFn_retract (f : ∀ i, X.basis i → Y.basis i)
    (hf : ∀ i, Function.Injective (f i)) :
    (ofFn (R := R) f).seq (ofFn f).transpose = id X := by
  refine Mat.ext fun i x z => ?_
  rw [ofFn_seq_apply, transpose_apply, Matrix.transpose_apply, ofFn_apply, id, ofFn_apply]
  classical
  exact if_congr ((hf i).eq_iff.trans eq_comm) rfl rfl

theorem ofFn_section (f : ∀ i, X.basis i → Y.basis i)
    (hf : ∀ i, Function.Bijective (f i)) :
    (ofFn (R := R) f).transpose.seq (ofFn f) = id Y := by
  refine Mat.ext fun i y z => ?_
  obtain ⟨x, rfl⟩ := (hf i).2 z
  simp only [← ofFn_seq_apply f _ i y x]
  rw [← seq_assoc, ofFn_retract f (fun i => (hf i).1),
    id_seq, seq_id]

/-- Checking a square whose verticals come from set maps, target side bijective. -/
theorem ofFn_comm (u : ∀ i, X.basis i → A.basis i) (v : ∀ i, Y.basis i → B.basis i)
    (hv : ∀ i, Function.Bijective (v i))
    (f : Mat X Y R) (g : Mat A B R)
    (comm : ∀ i y x, f i y x = g i (v i y) (u i x)) :
    f.seq (ofFn v) = (ofFn u).seq g := by
  have : f = ((ofFn u).seq g).seq (ofFn v).transpose := by
    refine Mat.ext fun i y x => ?_
    rw [seq_ofFn_transpose_apply, ofFn_seq_apply, comm]
  rw [this, seq_assoc, ofFn_section v hv, seq_id]

end Fn

/-- Inverse given by transpose in both directions. -/
structure Orthogonal [Semiring R] (f : Mat X Y R) : Prop where
  seq_transpose : f.seq f.transpose = id X
  transpose_seq : f.transpose.seq f = id Y

section Structural

variable [Semiring R]

theorem ofFn_orthogonal (f : ∀ i, X.basis i → Y.basis i)
    (hf : ∀ i, Function.Bijective (f i)) : Orthogonal (ofFn (R := R) f) :=
  ⟨ofFn_retract f fun i => (hf i).1, ofFn_section f hf⟩

theorem braid_orthogonal (X Y : Space s) : Orthogonal (braid (R := R) X Y) :=
  ofFn_orthogonal _ fun _ => (Equiv.prodComm ..).bijective

theorem assoc_orthogonal (X Y Z : Space s) : Orthogonal (assoc (R := R) X Y Z) :=
  ofFn_orthogonal _ fun _ => (Equiv.prodAssoc ..).bijective

theorem lUnit_orthogonal (X : Space s) : Orthogonal (lUnit (R := R) X) :=
  ofFn_orthogonal _ fun _ => (Equiv.punitProd _).bijective

theorem rUnit_orthogonal (X : Space s) : Orthogonal (rUnit (R := R) X) :=
  ofFn_orthogonal _ fun _ => (Equiv.prodPUnit _).bijective

theorem assoc_nat (f : Mat X A R) (g : Mat Y B R) (h : Mat Z C R) :
    ((f.tensor g).tensor h).seq (assoc _ _ _) = (assoc _ _ _).seq (f.tensor (g.tensor h)) :=
  ofFn_comm _ _ (fun _ => (Equiv.prodAssoc ..).bijective) _ _ fun _ _ _ => mul_assoc ..

@[simp]
theorem unit_entry (i : s.ι) (x y) : id (R := R) (.unit s) i x y = 1 := by
  rw [id, ofFn_apply, ite_eq_left (Subsingleton.elim ..)]

theorem lUnit_nat (f : Mat X Y R) :
    ((id (.unit s)).tensor f).seq (lUnit Y) = (lUnit X).seq f := by
  refine ofFn_comm _ _ (fun _ => (Equiv.punitProd _).bijective) _ _ fun _ _ _ => ?_
  rw [tensor_apply, unit_entry, one_mul]

theorem rUnit_nat (f : Mat X Y R) :
    (f.tensor (id (.unit s))).seq (rUnit Y) = (rUnit X).seq f := by
  refine ofFn_comm _ _ (fun _ => (Equiv.prodPUnit _).bijective) _ _ fun _ _ _ => ?_
  rw [tensor_apply, unit_entry, mul_one]

end Structural

theorem braid_nat [CommSemiring R] (f : Mat X A R) (g : Mat Y B R) :
    (f.tensor g).seq (braid A B) = (braid X Y).seq (g.tensor f) :=
  ofFn_comm _ _ (fun _ => (Equiv.prodComm ..).bijective) _ _ fun _ _ _ => mul_comm ..

section Map

variable [Semiring R] [Semiring S] (σ : R →+* S)

theorem map_seq (f : Mat X Y R) (g : Mat Y Z R) :
    (f.seq g).map σ = (f.map σ).seq (g.map σ) := by
  refine Mat.ext fun _ _ _ => ?_
  simp only [map_apply, seq_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem map_tensor (f : Mat X Y R) (g : Mat A B R) :
    (f.tensor g).map σ = (f.map σ).tensor (g.map σ) :=
  Mat.ext fun _ _ _ => map_mul σ _ _

theorem map_ofFn (f : ∀ i, X.basis i → Y.basis i) :
    (ofFn f).map σ = ofFn f := by
  refine Mat.ext fun _ _ _ => ?_
  simp [map_apply, ofFn_apply]

theorem map_add (f g : Mat X Y R) :
    map (f + g) σ = f.map σ + g.map σ :=
  Mat.ext fun _ _ _ => _root_.map_add σ _ _

theorem map_id (X : Space s) : (id X).map σ = id X :=
  map_ofFn σ _

end Map

end Mat

namespace Admission

variable [Ring R] {adm : ∀ {X Y : Space s}, Mat X Y R → Prop} (h : Admission adm)
include h

theorem id (X : Space s) : adm (.id X) := h.ofFn rfl _

theorem assoc (X Y Z : Space s) : adm (.assoc X Y Z) := h.ofFn (Nat.add_assoc ..) _

theorem braid (X Y : Space s) : adm (.braid X Y) := h.ofFn (Nat.add_comm ..) _

theorem lUnit (X : Space s) : adm (.lUnit X) := h.ofFn (Nat.zero_add _) _

theorem rUnit (X : Space s) : adm (.rUnit X) := by apply h.ofFn; rfl

end Admission

end OAI.NumberTheory.Langlands.OC
