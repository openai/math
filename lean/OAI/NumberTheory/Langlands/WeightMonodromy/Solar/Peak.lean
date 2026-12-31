module

public import Mathlib.Data.Fintype.Order
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Stamp
public import OAI.NumberTheory.Langlands.Bose.Label
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Vector stamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Tensor

variable {R : Type} [CommRing R]
variable {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
variable (m : RingSeminorm R)

theorem sup_nonneg (v : I → R) : 0 ≤ ⨆ i, m (v i) :=
  (apply_nonneg m _).trans (Finite.le_ciSup (fun i => m (v i)) (Classical.arbitrary I))

/-- Supremum seminorm on row coordinates. -/
def peak : RingSeminorm (I → R) where
  toFun v := ⨆ i, m (v i)
  map_zero' := by simp
  add_le' v w :=
    ciSup_le fun i => (map_add_le_add m (v i) (w i)).trans
      (add_le_add (Finite.le_ciSup (fun i => m (v i)) i) (Finite.le_ciSup (fun i => m (w i)) i))
  neg' v := by simp
  mul_le' v w :=
    ciSup_le fun i => (map_mul_le_mul m (v i) (w i)).trans
      (mul_le_mul (Finite.le_ciSup (fun i => m (v i)) i) (Finite.le_ciSup (fun i => m (w i)) i)
        (apply_nonneg ..) (sup_nonneg ..))

lemma peak_one : peak m (1 : I → R) = m 1 :=
  show (⨆ _ : I, m 1) = _ from ciSup_const

lemma le_peak (v : I → R) (i) : m (v i) ≤ peak m v := Finite.le_ciSup (fun i => m (v i)) _

lemma peak_le {v : I → R} {a} (h : ∀ i, m (v i) ≤ a) : peak m v ≤ a := ciSup_le h

lemma peak_pull (j : J → I) (v : I → R) : peak m (fun i => v (j i)) ≤ peak m v :=
  peak_le m fun _ => le_peak ..

namespace Stamp
variable {E : Type} {r x y : ℝ}
  {u v : Sheet E (I → R)} {u' v' : Sheet E (J → R)}
variable {m}

lemma pull (h : Stamp r (peak m) u v x) (f : J → I) :
    Stamp r (peak m) (u.map (fun w j => w (f j))) (v.map (fun w j => w (f j))) x :=
  h.map (peak_pull m f)

lemma tensor (h : Stamp r (peak m) u v x) (h' : Stamp r (peak m) u' v' y) :
    Stamp r (peak m)
      (u.zipWith u' (fun a b (ij : I × J) => a ij.1 * b ij.2))
      (v.zipWith v' (fun a b (ij : I × J) => a ij.1 * b ij.2)) (x*y) :=
  h.zip h' (apply_nonneg _) (apply_nonneg _) (fun a b =>
    peak_le m fun ij => (map_mul_le_mul m (a ij.1) (b ij.2)).trans
      (mul_le_mul (le_peak ..) (le_peak ..) (apply_nonneg ..) (apply_nonneg ..)))

omit [Nonempty J] in
lemma label (hm : m 1 ≤ 1) (p : E) (f : I → J) :
    Stamp r (peak m) (Bose.label p f) (Bose.label p f) (Nat.card J) := by
  let := Fintype.ofFinite J
  unfold Bose.label
  refine (diagonal _ _ (fun _ => apply_nonneg ..)).trans ?_
  trans ∑ _ : J, (1:ℝ)
  · apply Finset.sum_le_sum
    intro i _
    refine peak_le _ (fun j => ?_)
    split
    · exact hm
    · simp
  · simp [Nat.card_eq_fintype_card]

lemma prod {ι} (hm : m 1 ≤ 1) {u v : ι → Sheet E R} {c : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Stamp r m (u i) (v i) (c i)) :
    Stamp r m (∏ i ∈ s, u i) (∏ i ∈ s, v i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one hm
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma prod_pow {ι} [Fintype ι] (hm : m 1 ≤ 1) {u v : ι → Sheet E R}
    (h : ∀ i, Stamp r m (u i) (v i) x) :
    Stamp r m (∏ i, u i) (∏ i, v i) (x ^ Fintype.card ι) := by
  simpa using (prod hm (s := Finset.univ) (fun i _ => h i))

lemma scaleCost {A} {m : A → ℝ} {u v : Sheet E A}
    (h : Stamp r m u v x) (c : ℝ) (hc : 0 ≤ c) :
    Stamp r (fun a => c*m a) u v (c*x) := by
  cases h with
  | mk he h =>
    exact .mk he ((h.scale hc).mono (fun _ => (mul_assoc ..).le))

end Stamp

lemma seminorm_sum {ι : Type} (s : Finset ι) (f : ι → R) :
    m (∑ i ∈ s, f i) ≤ ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (map_add_le_add ..).trans (add_le_add le_rfl ih)

lemma Stamp.dot {K E : Type} [Fintype K] [Nonempty K] {m : RingSeminorm R}
    {r x y : ℝ} {a b c d : Sheet E (K → R)}
    (h : Stamp r (peak m) a b x) (j : Stamp r (peak m) c d y) :
    Stamp r m (a.zipWith c dotProduct) (b.zipWith d dotProduct)
      (Nat.card K * x * y) := by
  apply (h.scaleCost (Nat.card K) (by positivity)).zip j
    (fun _ => mul_nonneg (by positivity) (apply_nonneg ..)) (apply_nonneg _)
  intro v w
  rw [mul_assoc]
  calc
    _ ≤ ∑ i, m (v i * w i) := seminorm_sum ..
    _ ≤ ∑ _ : K, peak m v * peak m w :=
      Finset.sum_le_sum (fun _ _ => (map_mul_le_mul ..).trans
        (mul_le_mul (le_peak ..) (le_peak ..) (apply_nonneg ..) (apply_nonneg ..)))
    _ = _ := by simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
