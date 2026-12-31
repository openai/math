module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Tens.Decomp
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic

/-!
# Single-coordinate weights
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

open InnerProductSpace
open scoped PTensor

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

namespace Weight

variable [NormedSpace ℝ E]

/-- Inclusion of a single scalar coordinate. -/
def unary (i : Fin n) : ℝ →ₗ[ℝ] Weight n E :=
  (LinearMap.single ℝ (fun _ => ℝ) i).prod 0

/-- Inclusion of a single cross coordinate. -/
def edge (p : PairIdx n) : (E →L[ℝ] E) →ₗ[ℝ] Weight n E :=
  LinearMap.prod 0 (LinearMap.single ℝ (fun _ => E →L[ℝ] E) p)

variable (E)

lemma unary_fst (i : Fin n) (a : ℝ) (j : Fin n) :
    (unary i a : Weight n E).1 j = if j = i then a else 0 :=
  Pi.single_apply ..

lemma unary_snd (i : Fin n) (a : ℝ) :
    (unary i a : Weight n E).2 = 0 := by rfl

variable {E}

lemma edge_fst (p : PairIdx n) (x : E →L[ℝ] E) : (edge p x).1 = 0 := by rfl

lemma edge_snd (p : PairIdx n) (x : E →L[ℝ] E) (q : PairIdx n) :
    (edge p x).2 q = if q = p then x else 0 :=
  Pi.single_apply ..

lemma decomp (w : Weight n E) :
    ∑ i, unary i (w.1 i) + ∑ p, edge p (w.2 p) = w := by
  apply Prod.ext
  · funext i
    simp [Prod.fst_sum, unary_fst, edge_fst]
  · funext p
    simp [Prod.snd_sum, unary_snd, edge_snd]

end Weight

variable [InnerProductSpace ℂ E] [CompleteSpace E] (Q : QuatStr E)

attribute [local instance] InnerProductSpace.complexToReal

lemma wtT_single (i : Fin n) (x : PSquare ℝ E) :
    wtT Q (Tens.single i x) = Weight.unary i (PSquare.lift (innerSL ℝ) x) := by
  apply Prod.ext
  · funext j
    rw [wtT_fst, Tens.proj_single, Weight.unary_fst]
    split
    · rfl
    · exact map_zero _
  · funext p
    simp [wtT_snd, Tens.cross_single, Weight.unary_snd]

lemma wtT_pair (p : PairIdx n) (x : E ⊗π[ℝ] E) :
    wtT Q (Tens.pair p.i p.j x) = Weight.edge p (crossProj Q x) := by
  apply Prod.ext
  · funext i
    simp [wtT_fst, Tens.proj_pair, Weight.edge_fst]
  · funext q
    rw [wtT_snd, Tens.cross_pair, Weight.edge_snd]
    split
    · rfl
    · exact map_zero _

end OAI.NumberTheory.Langlands.HeckeLFunctions
