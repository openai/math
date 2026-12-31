module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Flares.Array
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph

/-!
# Many-color total
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Flares.Valid

open scoped Ac ENNReal
open FundamentalCurve Filter Topology TimeGroup

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {X Y Z : C}

variable {n : ℕ}

private lemma fixed {r : S.Flares n} (p : S.Cut X)
    (hp : ∀ i z, r.action.act (here i z) p = p)
    (v : Fin n → Time) : r.action.act v p = p := by
  let w (s : Finset (Fin n)) (j) := if j ∈ s then v j else 1
  rw [show v = w .univ by ext j : 1; simp [w]]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [show w ∅ = 1 from funext fun j => by simp [w], r.action.act_one_app]
  | @insert i s hi ih =>
    have eq : w (insert i s) = w s * here i (v i) := by
      funext j
      by_cases h : j = i <;> simp [w, here, h, hi]
    rw [eq, r.action.act_mul_app, ih, hp]

private lemma limit (U : Ultrafilter ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑ i, limUnder U (f i) = limUnder U (fun m => ∑ i, f i m) := by
  have h (i) : Tendsto (f i) U (𝓝 (limUnder U (f i))) := (U.map _).le_nhds_lim
  exact (tendsto_finsetSum _ (fun i _ => h i)).limUnder_eq.symm

variable {r : S.Flares n} (h : r.Valid)
include h

lemma fix {f : S.A X Y} (hf : r.total.cost f = 0) (v) :
    r.tr v f = f := by
  apply S.graph_inj.mp
  rw [tr, ← Shift.graph]
  refine fixed (S.graph f) (r := r) ?_ v
  intro i z
  exact (((r.beam i).shift z).graph f).trans
    (congrArg S.graph ((h.beam i).fix z (r.zero hf i)))

theorem total : r.total.Valid where
  map f := Finset.sum_eq_zero (s := .univ) (fun i _ => (h.beam i).map f)
  add f g := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h.beam i).add f g
  seq f g := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h.beam i).seq f g
  inv e := by
    simp only; exact Finset.sum_congr rfl fun i _ => (h.beam i).inv e
  whisker f Z hz := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (h.beam i).whisker f Z hz
  cont _ p := (h.cont p).comp (continuous_pi fun _ => continuous_id)
  fix z _ hf := h.fix hf (diag z)
  scale z f := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h.scale (diag z) i f
  lsc {_ _ f} _ U ht :=
    (Finset.sum_le_sum (s := .univ) fun i _ => (h.beam i).lsc U ht).trans_eq
      (limit U (fun i m => (r.beam i).cost (f m)))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Flares.Valid
