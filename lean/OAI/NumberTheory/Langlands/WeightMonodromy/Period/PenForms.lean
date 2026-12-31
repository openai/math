module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pivot
public import OAI.NumberTheory.Langlands.PassiveGraph

/-!
# Pivot coordinates and graphs

Basic pivot readings. The graph construction uses stamps of any one
source and target color; these are redyed without changing their
horizontal evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix OpMat

variable {I J L T : Type} {P : Spread} {U : UFrame T}
  (K : Kit P U) (s : I → Bool)
  {M : T → Type} {b c : Bool}
  {R : Type} [Ring R]

/-- Change either or both sides of a stamp without affecting any
horizontal evaluation. -/
def Kit.dye (d e : Bool) (f : K.Stamp M b c) : K.Stamp M d e :=
  ((K.t c e).mul f).mul (K.t d b)

theorem Postal.ev_dye {K : Kit P U} (p : Postal K M R) (d e : Bool) (f : K.Stamp M b c) :
    p.ev (K.dye d e f) = p.ev f := by
  rw [Kit.dye, p.ev_mul, p.ev_mul, p.ev_t, p.ev_t, one_mul, mul_one]

namespace PivotPen

def axes (e : J ↪ I) : PivotPen K s M e where
  f j := K.get s (e j)
  slide _ _ _ _ _ _ := rfl

theorem axes_read (e : J ↪ I) (t) (a : M t) (x j) :
    (axes K s e).read t a x j = x (e j) := rfl

theorem axes_cols [DecidableEq I] (e : J ↪ I) (p : Postal K M R) :
    (axes K s e).cols p = inc e := by
  ext
  rw [cols, Matrix.of_apply, axes, p.col_get]
  rfl

variable [Fintype L] {e : J ↪ I} {o : L ↪ I} (h : Apart e o)
  (C : Matrix L J (K.Stamp M b c))

def stamped (h : Apart e o) (C : Matrix L J (K.Stamp M b c)) : PivotPen K s M e where
  f j :=
    K.get s (e j) + K.block s o (fun l => K.dye (s (e j)) (s (o l)) (C l j))
  slide t a x y hxy j := by
    have ho (l) : x (o l) = y (o l) := by
      apply (Pivot.rest_eq e).mp hxy
      rintro ⟨j', hj'⟩
      exact h _ _ hj'
    simp [Kit.block_apply, ho]

theorem stamped_cols [DecidableEq I] [DecidableEq J] [Fintype J]
    (p : Postal K M R) :
    (stamped K s h C).cols p = graph e o (C.map p.ev) := by
  apply columns
  intro j
  rw [cols_cell, stamped, map_add, p.col_get, p.col_block,
    graph, Matrix.add_mul, inc_cell, Matrix.mul_assoc]
  congr 2
  ext
  rw [asCol_apply, p.ev_dye, mul_inc_cell]
  rfl

end PivotPen

namespace Postal

variable {K} (p : Postal K M R)

/-- Horizontally realizable by a stamp. -/
def prints : Subring R where
  __ := (p.ev (b := false) (c := false)).range
  one_mem' := ⟨1, p.ev_one false⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f.mul g, p.ev_mul ..⟩

theorem prints_ev (f : K.Stamp M b c) : p.ev f ∈ p.prints :=
  ⟨_, p.ev_dye false false f⟩

theorem prints_coeff (b : Bool) (f) : p.coeff b f ∈ p.prints :=
  p.prints_ev _

theorem prints_hi (b : Bool) (j) : p.hi b j ∈ p.prints :=
  p.prints_ev _

theorem prints_matrix (x : Matrix I J R) (h : ∀ i j, x i j ∈ p.prints) :
    ∃ C : Matrix I J (K.Stamp M false false), C.map p.ev = x := by
  have h' (i j) : ∃ f : K.Stamp M false false, p.ev f = x i j := h i j
  choose f hf using h'
  exact ⟨Matrix.of f, Matrix.ext hf⟩

end Postal

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
