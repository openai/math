module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.RowOperations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations

/-!
# Laurent-polynomial presentations

Positive primitive presentations with Laurent-polynomial entries admit
specialization by a coefficient embedding and a tuple of nonzero values.
The projection to the presented coordinates is surjective at every such
specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel Presentation Sampling Matrix Classical

structure ArithmeticPresentation (J X : Type) where
  K : Type
  [fintype : Fintype K]
  rows : Row J (K ⊕ X)

attribute [instance] ArithmeticPresentation.fintype

/-! ## Shear-reflection for meets -/

def shear (X : Type) [DecidableEq X] (R : Type) [Ring R] : Matrix (X ⊕ X) (X ⊕ X) R :=
  fromBlocks (-1) 1 0 1

section
variable (X : Type) [DecidableEq X] [Fintype X]

lemma shear_twice (R : Type) [Ring R] :
    shear X R * shear X R = 1 := by
  simp [shear, fromBlocks_multiply]

lemma shear_onto (R : Type) [Ring R] : Onto (shear X R) :=
  Onto.of_inverse _ (shear_twice X R)

lemma shear_surj : Surj (shear X ℂ) :=
  shear_onto X ℂ

variable {J : Type} [Fintype J]

omit [Fintype X] in
lemma shear_run (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    Laurent.run σ z (shear X (Laurent J)) = shear X ℂ := by
  ext (i|i) (j|j) <;> simp [shear, Laurent.run_apply, one_apply]

lemma shear_heightBound (u : HeightScope) : HasHeightBound u 3 (shear X (Laurent J)) := by
  rw [show shear X (Laurent J) = fromRows (fromCols (-1) 1) (fromCols 0 1) from by
    ext (i|i) (j|j) <;> rfl]
  exact ((HasHeightBound.one.neg.cols HasHeightBound.one).rows (HasHeightBound.zero.cols HasHeightBound.one)).mono (by norm_num)

end

/-! ## ArithmeticPresentation operations -/

variable {J X Y : Type}

namespace ArithmeticPresentation

@[implicit_reducible]
def leaf (r : Row J X) : ArithmeticPresentation J X where
  K := Empty
  rows := r.rows _ (Equiv.emptySum _ _).injective

@[implicit_reducible]
def reindex (t : ArithmeticPresentation J X) (e : X ≃ Y) : ArithmeticPresentation J Y where
  K := t.K
  rows := t.rows.rows _ ((Equiv.refl _).sumCongr e.symm).injective

variable {R : Bool → Type}

@[implicit_reducible]
def sigma (ts : ∀ i, ArithmeticPresentation J (R i)) : ArithmeticPresentation J (Sigma R) where
  K := Σ i, (ts i).K
  rows := (Row.sigma (fun i => (ts i).rows)).rows _ (Equiv.sigmaSumDistrib _ _).symm.injective

@[implicit_reducible]
def sides (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) (i : Bool) : ArithmeticPresentation J (bif i then Y else X) :=
  Bool.rec (motive := fun i => ArithmeticPresentation J (bif i then Y else X)) t s i

@[implicit_reducible]
def sum (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) : ArithmeticPresentation J (X ⊕ Y) :=
  (sigma (sides t s)).reindex (Equiv.sumEquivSigmaBool X Y).symm

variable [Fintype X] [Fintype Y]

@[implicit_reducible]
def fiber (t : ArithmeticPresentation J (X ⊕ Y)) : ArithmeticPresentation J Y where
  K := t.K ⊕ X
  rows := t.rows.rows _ (Equiv.sumAssoc ..).injective

@[implicit_reducible]
def push (t : ArithmeticPresentation J X) (M : Matrix Y X (Laurent J)) (h : Onto M) : ArithmeticPresentation J Y where
  K := t.K
  rows := t.rows.push (fromBlocks 1 0 0 M) (Onto.one.blocks h)

lemma onto_cols [DecidableEq Y] (M : Matrix Y X (Laurent J)) :
    Onto (fromCols M (1 : Matrix Y Y (Laurent J))) := fun y =>
  ⟨Sum.elim 0 y, by rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]⟩

@[implicit_reducible]
def merge [DecidableEq Y] (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) (M : Matrix Y X (Laurent J)) :
    ArithmeticPresentation J Y :=
  (t.sum s).push (fromCols M 1) (onto_cols M)

@[implicit_reducible]
def meet [DecidableEq X] (t s : ArithmeticPresentation J X) : ArithmeticPresentation J X :=
  ((t.sum s).push _ (shear_onto X _)).fiber

/-! ## Evaluation -/

variable [Fintype J]

@[implicit_reducible]
def eval (t : ArithmeticPresentation J X) (σ : ℂ →+* ℂ) (z : J → ℂˣ) : PP X where
  K := t.K
  gen := t.rows.eval σ z

section
variable (σ : ℂ →+* ℂ) (z : J → ℂˣ)

lemma eval_leaf (r : Row J X) :
    (leaf r).eval σ z = (r.eval σ z).pp := rfl

lemma eval_reindex (t : ArithmeticPresentation J X) (e : X ≃ Y) :
    (t.reindex e).eval σ z = (t.eval σ z).reindex e := rfl

lemma eval_sigma [∀ i, Fintype (R i)] (ts : ∀ i, ArithmeticPresentation J (R i)) :
    (sigma ts).eval σ z = PP.sigma (fun i => (ts i).eval σ z) := by
  simp only [sigma, eval, Row.eval_rows, Row.eval_sigma]
  rfl

lemma eval_sum (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) :
    (t.sum s).eval σ z = (t.eval σ z).sum (s.eval σ z) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => inferInstanceAs (Fintype X)
    | true => inferInstanceAs (Fintype Y)
  rw [sum, eval_reindex, eval_sigma,
    show (fun i => (sides t s i).eval σ z) = PP.sides (t.eval σ z) (s.eval σ z) from by
      funext i; cases i <;> rfl]
  rfl

lemma eval_fiber (t : ArithmeticPresentation J (X ⊕ Y)) :
    t.fiber.eval σ z = (t.eval σ z).fiber := rfl

lemma eval_push (t : ArithmeticPresentation J X) (M : Matrix Y X (Laurent J)) (h : Onto M) :
    (t.push M h).eval σ z = (t.eval σ z).push (Laurent.run σ z M) (h.run σ z) := by
  have r : Laurent.run σ z (fromBlocks (1 : Matrix t.K t.K (Laurent J)) 0 0 M) =
      fromBlocks 1 0 0 (Laurent.run σ z M) := by
    ext (i|i) (j|j) <;> simp [Laurent.run_apply, one_apply]
  simp only [eval, PP.push, push, Row.eval_push, r]

lemma eval_merge [DecidableEq Y] (t : ArithmeticPresentation J X) (s : ArithmeticPresentation J Y) (M : Matrix Y X (Laurent J)) :
    (t.merge s M).eval σ z = (t.eval σ z).merge (s.eval σ z) (Laurent.run σ z M) := by
  have r : Laurent.run σ z (fromCols M (1 : Matrix Y Y (Laurent J))) =
      fromCols (Laurent.run σ z M) 1 := by
    ext i (j|j) <;> simp [Laurent.run_apply, one_apply]
  simp only [merge, PP.merge, eval_push, eval_sum, r]

lemma eval_meet [DecidableEq X] (t s : ArithmeticPresentation J X) :
    (t.meet s).eval σ z =
      (((t.eval σ z).sum (s.eval σ z)).push _ (shear_surj X)).fiber := by
  simp only [meet, eval_fiber, eval_push, eval_sum, shear_run]

end

/-! ## Budgets -/

/-- ArithmeticPresentation validity, including site count cap N. -/
structure OK (t : ArithmeticPresentation J X) (μ : Places.Law) (N : ℕ) (d e c : ℝ) : Prop where
  valid : t.rows.Valid μ d e c
  sites : t.rows.portLayout.sites.card ≤ N

variable {μ : Places.Law} {N : ℕ} {d e c : ℝ}

lemma ok_leaf {r : Row J X} (hr : r.Valid μ d e c) (hn : r.portLayout.sites.card ≤ N) :
    (leaf r).OK μ N d e c :=
  ⟨hr.rows _ (Equiv.injective _), hn⟩

lemma push_heightBound {u : HeightScope} {t : ArithmeticPresentation J X} (h : HasHeightBound u c t.rows.mat)
    {M : Matrix Y X (Laurent J)} (hM : Onto M) {b} (hm : HasHeightBound u b M) :
    HasHeightBound u ((1+b)+c) (t.push M hM).rows.mat := by
  unfold push Row.push
  simpa only [zero_add] using (HasHeightBound.one.blocks hm).mul h

namespace OK

variable {t : ArithmeticPresentation J X}

lemma mono (h : t.OK μ N d e c) {N' d' e' c'} (hn : N ≤ N') (hd : d ≤ d') (he : e ≤ e')
    (hc : c ≤ c') : t.OK μ N' d' e' c' :=
  ⟨h.valid.mono hd he hc, h.sites.trans hn⟩

lemma reindex (h : t.OK μ N d e c) (f : X ≃ Y) : (t.reindex f).OK μ N d e c :=
  ⟨h.valid.rows _ (Equiv.injective _), h.sites⟩

lemma fiber {t : ArithmeticPresentation J (X ⊕ Y)} (h : t.OK μ N d e c) : t.fiber.OK μ N d e c :=
  ⟨h.valid.rows _ (Equiv.injective _), h.sites⟩

lemma push (h : t.OK μ N d e c) {M : Matrix Y X (Laurent J)} (hM : Onto M)
    {b} (hm : HasHeightBound (.all μ) b M) :
    (t.push M hM).OK μ N d e ((1+b)+c) := by
  refine ⟨?_, h.sites⟩
  simpa only [ArithmeticPresentation.push,zero_add] using
    h.valid.push _ (Onto.one.blocks hM) (HasHeightBound.one.blocks hm)

lemma sigma [∀ i, Fintype (R i)] (ts : ∀ i, ArithmeticPresentation J (R i))
    (h : ∀ i, (ts i).OK μ N d e c) :
    (sigma ts).OK μ (2*N) (Row.overhead N*d) (5*e) (1+(c+c)) :=
  ⟨(Row.valid_sigma (fun i => (ts i).rows) (fun i => (h i).valid)
    (fun i => (h i).sites)).rows _ (Equiv.injective _),
    Row.sites_sigma _ (fun i => (h i).sites)⟩

lemma sum {s : ArithmeticPresentation J Y} (h : t.OK μ N d e c) (k : s.OK μ N d e c) :
    (t.sum s).OK μ (2*N) (Row.overhead N*d) (5*e) (1+(c+c)) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => inferInstanceAs (Fintype X)
    | true => inferInstanceAs (Fintype Y)
  exact (sigma (sides t s) (by rintro (_|_); exact h; exact k)).reindex _

end OK

end ArithmeticPresentation
end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
