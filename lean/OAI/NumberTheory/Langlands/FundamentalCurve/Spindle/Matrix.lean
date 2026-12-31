module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.Data.Matrix.Mul
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Matrix actions on columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

variable {C : Ac} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {X Y Z A B E : C}

namespace Pack

section
variable (p : Pack X A I) (q : Pack Y B J) (r : Pack Z E K)

/-- A map specified by its matrix of morphisms (row first). -/
def matrix (f : J → I → Mor X Y) : Mor A B :=
  q.lift fun j ↦ p.desc (f j)

lemma ext_matrix {g g' : Mor A B}
    (h : ∀ i j, p.inc i ≫ₐ g ≫ₐ q.proj j = p.inc i ≫ₐ g' ≫ₐ q.proj j) : g = g' :=
  q.ext_in fun j ↦ p.ext_out fun i ↦ h i j

variable (f : J → I → Mor X Y)

lemma matrix_proj (j) : p.matrix q f ≫ₐ q.proj j = p.desc (f j) :=
  lift_proj ..

@[simp] lemma inc_matrix_proj (i j) :
    p.inc i ≫ₐ p.matrix q f ≫ₐ q.proj j = f j i := by rw [matrix_proj, inc_desc]

lemma inc_matrix (i) : p.inc i ≫ₐ p.matrix q f = q.lift fun j ↦ f j i :=
  q.ext_in fun j ↦ by rw [Mor.seq_assoc, inc_matrix_proj, lift_proj]

lemma seq_sum (a : Mor A B) (b : Mor B E) :
    a ≫ₐ b = ∑ j, (a ≫ₐ q.proj j) ≫ₐ (q.inc j ≫ₐ b) := by
  conv_lhs => rw [← Mor.aid_seq b, ← q.total, Mor.sum_seq, Mor.seq_sum]
  simp
lemma seq_matrix (g : K → J → Mor Y Z) :
    p.matrix q f ≫ₐ q.matrix r g =
    p.matrix r fun k i ↦ ∑ j, f j i ≫ₐ g k j := by
  apply p.ext_matrix r
  intro i k
  rw [inc_matrix_proj, Mor.seq_assoc,
    ← Mor.seq_assoc (p.inc i), q.seq_sum (p.inc i ≫ₐ _)]
  simp only [Mor.seq_assoc (p.inc i), inc_matrix_proj]

lemma map_matrix {D : Ac} (F : AF C D) :
    F.map (p.matrix q f) =
    (p.af F).matrix (q.af F) fun j i ↦ F.map (f j i) := by
  apply (p.af F).ext_matrix (q.af F)
  intro i j
  rw [inc_matrix_proj]
  change F.map _ ≫ₐ F.map _ ≫ₐ F.map _ = _
  rw [← F.map_seq, ← F.map_seq, inc_matrix_proj]

end

end Pack

variable {R : Type*} [Semiring R]

namespace Pack

variable (p : Pack X A I) (q : Pack X B J) (s : R →+* Mor X X)

/-- Scalar matrix acts on a column (row first). -/
def lin (M : Matrix J I R) : Mor A B :=
  p.matrix q fun j i ↦ s (M j i)

@[simp] lemma inc_lin_proj (M : Matrix J I R) (i j) :
    p.inc i ≫ₐ p.lin q s M ≫ₐ q.proj j = s (M j i) :=
  inc_matrix_proj ..

lemma lin_proj (M : Matrix J I R) (j) :
    p.lin q s M ≫ₐ q.proj j = ∑ i, p.proj i ≫ₐ s (M j i) :=
  matrix_proj ..

lemma inc_lin (M : Matrix J I R) (i) :
    p.inc i ≫ₐ p.lin q s M = ∑ j, s (M j i) ≫ₐ q.inc j :=
  inc_matrix ..

@[simp] lemma lin_zero : p.lin q s 0 = 0 := by
  apply p.ext_matrix q
  intro i j
  simp

lemma lin_add (M N : Matrix J I R) :
    p.lin q s (M + N) = p.lin q s M + p.lin q s N := by
  apply p.ext_matrix q
  intro i j
  simp [Mor.add_seq, Mor.seq_add]

@[simp] lemma lin_one [DecidableEq I] : p.lin p s 1 = aid A := by
  apply p.ext_matrix p
  intro i j
  rw [inc_lin_proj, Matrix.one_apply]
  split
  · subst j
    simp [Mor.one_def]
  · rename_i h
    simp [p.off (Ne.symm h)]

lemma seq_lin (r : Pack X E K) (M : Matrix J I R) (N : Matrix K J R) :
    p.lin q s M ≫ₐ q.lin r s N = p.lin r s (N * M) := by
  simp only [lin, seq_matrix, Matrix.mul_apply, map_sum, map_mul, Mor.mul_def]

lemma map_lin {D : Ac} (F : AF C D) (t : R →+* Mor (F X) (F X))
    (h : ∀ a, F.map (s a) = t a) (M : Matrix J I R) :
    F.map (p.lin q s M) = (p.af F).lin (q.af F) t M := by
  simp only [lin, map_matrix, h]

lemma lin_natural {A' B' : C} (p' : Pack Y A' I) (q' : Pack Y B' J)
    (t : R →+* Mor Y Y) (f : Mor X Y) (h : ∀ a, s a ≫ₐ f = f ≫ₐ t a)
    (M : Matrix J I R) :
    p.lin q s M ≫ₐ q.map q' f = p.map p' f ≫ₐ p'.lin q' t M := by
  apply p.ext_matrix q'
  intro i j
  rw [Mor.seq_assoc, map_proj, ← Mor.seq_assoc (p.lin ..),
    ← Mor.seq_assoc, inc_lin_proj]
  rw [Mor.seq_assoc, ← Mor.seq_assoc (p.inc i) (p.map ..),
    inc_map, Mor.seq_assoc f, inc_lin_proj, h]

lemma lin_re {I' J' : Type} [Fintype I'] [Fintype J']
    (e : I' ≃ I) (d : J' ≃ J) (M : Matrix J' I' R) :
    (p.re e).lin (q.re d) s M = p.lin q s (M.submatrix d.symm e.symm) := by
  apply (p.re e).ext_matrix (q.re d)
  intro i j
  rw [inc_lin_proj]
  change _ = p.inc (e i) ≫ₐ _ ≫ₐ q.proj (d j)
  simp

lemma lin_eval [Abel C] (M : Matrix J I R) (x : El A) (j) :
    q.proj j (p.lin q s M x) = ∑ i, s (M j i) (p.proj i x) := by
  rw [← Mor.seq_apply, lin_proj]
  simp

end Pack

/-- Column specialization of `Pack.lin`. -/
abbrev Col.lin (c d : Col) (s : R →+* Mor X X) (M : Matrix d.pos c.pos R) :
    Mor (c.eval X) (d.eval X) :=
  (c.pack X).lin (d.pack X) s M

lemma Col.lin_copies (s : R →+* Mor X X) (M : Matrix J I R) :
    (copies I X).lin (copies J X) s M =
    (num I).lin (num J) s
      (M.submatrix (positions J).symm (positions I).symm) :=
  Pack.lin_re ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
