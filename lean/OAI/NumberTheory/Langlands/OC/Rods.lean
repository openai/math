module

public import OAI.NumberTheory.Langlands.OC.Mat.Tame
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Langlands.OC.MatBasic

/-! Diagonal matrices and their proposed width formula. -/

@[expose] public section

noncomputable section

open Filter Classical

namespace OAI.NumberTheory.Langlands.OC

variable {s : Scale}

/-- A varying diagonal. -/
abbrev Rods (X : Space s) (R : Type) := ∀ i : s.ι, X.basis i → R

/-- Contribution of a diagonal value of norm x, window width w, normalization k. -/
def reach (w k x : ℝ) : ℝ :=
  if x = 0 then 0 else max (w + Real.log x / k) 0

namespace Rods

variable {X : Space s} {R : Type}

def diag [Zero R] (d : Rods X R) : Mat X X R :=
  fun i => Matrix.diagonal (d i)

theorem diag_apply [Zero R] (d : Rods X R) (i y x) :
    diag d i y x = if y = x then d i y else 0 := by
  rw [diag]
  exact Matrix.diagonal_apply ..

def size [Norm R] (d : Rods X R) (w : ℝ) (i : s.ι) : ℝ :=
  (∑ x, reach w (s.K i) ‖d i x‖) / (s.K i : ℝ) ^ X.grade

end Rods

namespace Rods

variable {X : Space s} {R : Type}
variable (S : ∀ i, Set (X.basis i))

/-- Sub-list basis. -/
abbrev part : Space s where
  grade := X.grade
  basis i := ↥(S i)
  bound := by
    obtain ⟨c,h⟩ := X.bound
    exact ⟨c,h.mono fun i e => le_trans (Fintype.card_subtype_le _) e⟩

abbrev sub (d : Rods X R) : Rods (part S) R :=
  fun i x => d i x

theorem atMost_sub [SeminormedRing R] (d : Rods X R) {c}
    (h : (diag d).AtMost c) : (diag (sub S d)).AtMost c :=
  fun t e => (h t e).mono fun i hi y x => by
    simpa [diag_apply, sub, Subtype.ext_iff] using hi y x

theorem size_split [Norm R] (d : Rods X R) (w : ℝ) (i) :
    size d w i = size (sub S d) w i + size (sub Sᶜ d) w i := by
  simp only [size, sub]
  rw [← add_div]
  apply congrArg (· / _)
  convert (Fintype.sum_subtype_add_sum_subtype (· ∈ S i) (fun x => reach w _ ‖d i x‖)).symm; rfl

variable [Semiring R]

abbrev emb : Mat (part S) X R :=
  Mat.ofFn fun _ => Subtype.val

theorem emb_id : (emb (R := R) S).seq (emb S).transpose = .id _ :=
  Mat.ofFn_retract _ (fun _ => Subtype.val_injective)

theorem emb_disjoint (T : ∀ i, Set (X.basis i)) (h : ∀ i, Disjoint (S i) (T i)) :
    (emb (R := R) S).seq (emb T).transpose = 0 := by
  apply Mat.ext
  rintro i ⟨y,hy⟩ ⟨x,hx⟩
  have ne : y ≠ x := by rintro rfl; exact Set.disjoint_left.mp (h i) hx hy
  rw [emb, Mat.ofFn_seq_apply, Mat.transpose_apply, Matrix.transpose_apply,
    emb, Mat.ofFn_apply, ite_eq_right ne]
  rfl
private theorem mul_diag {α : Type} (d : Rods X R) (i)
    (M : Matrix α (X.basis i) R) (y x) :
    (M * diag d i) y x = M y x * d i x := Matrix.mul_diagonal ..



private theorem emp (d : Rods X R) (i y x) :
    ((emb S).transpose.seq ((diag (sub S d)).seq (emb S))) i y x =
      if x ∈ S i then diag d i y x else 0 := by
  rw [Mat.seq_apply, Mat.seq_apply, Matrix.mul_apply]
  have term (z : (part S).basis i) :
      (((emb S) i : Matrix _ _ R) * (diag (sub S d)) i) y z *
        (emb S).transpose i z x = if (z : X.basis i) = x then diag d i y x else 0 := by
    rw [mul_diag, Mat.transpose_apply, Matrix.transpose_apply]
    simp only [emb, Mat.ofFn_apply, sub]
    split_ifs with h k k
    · simp [diag_apply, ←k, ←h]
    · simp
    · simp [diag_apply, ←k, Ne.symm h]
    · simp
  simp only [term]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨x,h⟩ : (part S).basis i)]
    · simp
    · intro b _ ne; exact ite_eq_right fun e => ne (Subtype.ext e)
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro z _
    exact ite_eq_right (fun (e : z.val = x) => h (e ▸ z.property))

theorem diag_split (d : Rods X R) :
    diag d = (emb S).transpose.seq ((diag (sub S d)).seq (emb S)) +
      (emb Sᶜ).transpose.seq ((diag (sub Sᶜ d)).seq (emb Sᶜ)) := by
  apply Mat.ext
  intro i y x
  rw [Pi.add_apply, Matrix.add_apply, emp, emp]
  by_cases h : x ∈ S i
  · rw [ite_eq_left h, ite_eq_right (show x ∉ Sᶜ i from fun k => k h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (show x ∈ Sᶜ i from h), zero_add]

end Rods
end OAI.NumberTheory.Langlands.OC
