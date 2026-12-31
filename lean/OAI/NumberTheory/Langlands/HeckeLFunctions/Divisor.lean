module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Coords
public import OAI.NumberTheory.Langlands.WeightMoments
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dvs

/-!
# Divisor weights

Paper 3 §10 (`def:weight`). The input `d` below is the unary divisor
degree.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {Y : Type} [TopologicalSpace Y]

variable (H : Harmonic K)

/-- Weight contributed by one graph profile. -/
def wtGraph {n : ℕ} (p : PairIdx n) : C_c(TimeGroup K, ℝ) →ₗ[ℝ] Weight n H :=
  (Weight.unary p.i).comp graphMu +
  (Weight.unary p.j).comp graphNu -
  (2 : ℝ)⁻¹ • (Weight.edge p).comp (graphOpR H)

lemma wtGraph_apply {n : ℕ} (p : PairIdx n) (b : C_c(TimeGroup K, ℝ)) :
    wtGraph H p b = Weight.unary p.i (graphMu b) + Weight.unary p.j (graphNu b)
      + Weight.edge p (-((2 : ℝ)⁻¹ • graphOpR H b)) := by
  rw [map_neg, map_smul, ← sub_eq_add_neg]
  rfl

variable (d : C_c(Y, ℝ) →ₗ[ℝ] ℝ) (P : Permission (TimeGroup K))

/-- Weight of a permitted divisor on a power. -/
def wtP : P.Dvs Y →ₗ[ℝ] Weight P.n H where
  toFun h := ∑ i, Weight.unary i (d (h.1 i)) + ∑ p, wtGraph H p (h.2 p)
  map_add' := by intros; simp [Finset.sum_add_distrib]; abel
  map_smul' := by intros; simp [-smul_eq_mul, smul_add, Finset.smul_sum]

lemma wtP_apply (h : P.Dvs Y) :
    wtP H d P h = ∑ i, Weight.unary i (d (h.1 i)) + ∑ p, wtGraph H p (h.2 p) := by rfl

lemma wtP_unary (i : Fin P.n) (f : C_c(Y, ℝ)) :
    wtP H d P (P.unary Y i f) = Weight.unary i (d f) := by
  simp [wtP_apply]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

lemma wtP_graph (p : PairIdx P.n) (b : CcOn (P.perm p)) :
    wtP H d P (P.graph Y p b) = wtGraph H p b := by
  simp [wtP_apply]
  rw [Fintype.sum_eq_single p]
  · simp
  · intro q hq
    simp [hq]

lemma wtP_snd (h : P.Dvs Y) (p : PairIdx P.n) :
    (wtP H d P h).2 p = -((2 : ℝ)⁻¹ • graphOpR H (h.2 p)) := by
  simp [wtP_apply, wtGraph_apply, Prod.snd_sum, Weight.unary_snd, Weight.edge_snd]

lemma wtP_commutes (h : P.Dvs Y) (p : PairIdx P.n) :
    H.quat.Commutes ((wtP H d P h).2 p) := by
  rw [wtP_snd]
  intro q x
  simp only [neg_apply, smul_apply, map_neg, map_smul, commutes_graphOpR H _ q x]

lemma wtP_fst (h : P.Dvs Y) (i : Fin P.n) :
    (wtP H d P h).1 i = d (h.1 i)
      + ∑ p : PairIdx P.n, ((if i = p.i then graphMu (h.2 p).1 else 0)
        + (if i = p.j then graphNu (h.2 p).1 else 0)) := by
  simp [wtP_apply, wtGraph_apply, Prod.fst_sum, Weight.unary_fst, Weight.edge_fst]

end OAI.NumberTheory.Langlands.HeckeLFunctions
