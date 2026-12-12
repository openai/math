module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! Every period ring element is a matrix entry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

private def shear (a : Matrix n m ℂ) : GL (n ⊕ m) ℂ where
  val := fromBlocks 1 a 0 1
  inv := fromBlocks 1 (-a) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

private lemma shear_rat {k : Type} [Field k] [Algebra k ℂ] (c : k) (i : n) (j : m) :
    IsRationalPoint k (shear (single i j (algebraMap k ℂ c))) := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff]
  rintro (_|_) (_|_) σ hσ <;> simp [shear, single, one_apply]
  split
  · exact hσ c
  · exact map_zero _

variable {p : Pred K I}

private def Entry (p : Pred K I) (z : ℂ) : Prop :=
  ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z

private lemma Entry.add (hp : p.TensorClosed) {x y : ℂ}
    (hx : Entry p x) (hy : Entry p y) (c : K) :
    Entry p (x + c * y) := by
  obtain ⟨n,X,hX,i,j,rfl⟩ := hx
  obtain ⟨m,Y,hY,i',j',rfl⟩ := hy
  have h := (isHom_changeFrames (X := X.sum Y)
    (shear_rat (-1 : ℚ) j j') (shear_rat c i i')).isomorphic (glLinear _).bijective
  refine ⟨.of _, _, hp.subquotient (hp.sum hX hY) h.symm.subquotient, .inl i, .inr j', ?_⟩
  simp [changeFrames, shear, sum, glSum, fromBlocks_multiply,
    single_mul_apply_same, mul_single_apply_same]

lemma TensorClosed.entry (hp : p.TensorClosed) {z : ℂ} (hz : z ∈ p.periodRing) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z := by
  rw [periodRing_eq_adjoin hp.dual] at hz
  change Entry p z
  induction hz using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c =>
    have u : Entry p 1 := ⟨.of Unit, _, hp.unit, (), (), rfl⟩
    simpa using Entry.add hp u u (c-1)
  | add _ _ _ _ h h' => simpa using Entry.add hp h h' 1
  | mul _ _ _ _ h h' =>
    obtain ⟨n,_,hX,i,j,rfl⟩ := h
    obtain ⟨m,_,hY,i',j',rfl⟩ := h'
    exact ⟨.of _, _, hp.tens hX hY, (i,i'), (j,j'), rfl⟩

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
