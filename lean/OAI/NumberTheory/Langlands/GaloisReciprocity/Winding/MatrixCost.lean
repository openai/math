module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Budget
import Mathlib.Tactic.Ring

/-!
# Convenient matrix formulas to supply scalar budgets

We expose only a common linear coefficient `m`, corresponding to
width times moment of a unit-age single stamp (scaled if needed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

variable {ι : Type*} [Fintype ι]

/-- Linear plus quadratic cost at `x`. -/
def mc (m : ℝ) (Q : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  m * ∑ i, x i + ∑ i, ∑ j, x i * x j * Q i j

/-- Has a given matrix form on an age box. -/
def MatrixCost (f : (ι → ℝ) → ℝ) (c : ι → ℝ) (m : ℝ) : Prop :=
  ∃ Q, Set.EqOn f (mc m Q) (Set.Icc 0 c)

lemma mc_smul (m : ℝ) (Q : ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) :
    mc m Q (t • x) =
      m * (∑ i, x i) * t + (mc m Q x - m * ∑ i, x i) * t^2 := by
  simp only [mc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, add_sub_cancel_left]
  congr 1
  · ring
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mc_cube (m : ℝ) (Q : ι → ι → ℝ) (x y z : ι → ℝ) :
    mc m Q (x + y) + mc m Q (x + z) - mc m Q (x + y + z) - mc m Q x =
      mc m Q y + mc m Q z - mc m Q (y + z) := by
  let q (u : ι → ℝ) := ∑ i, ∑ j, u i * u j * Q i j
  have hq : q (x + y) + q (x + z) - q (x + y + z) - q x = q y + q z - q (y + z) := by
    simp only [q, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have he (u) : mc m Q u = m * (∑ i, u i) + q u := rfl
  simp only [he, Pi.add_apply, Finset.sum_add_distrib]
  linarith only [hq]

lemma mc_zero (m : ℝ) (Q : ι → ι → ℝ) : mc m Q 0 = 0 := by simp [mc]

namespace MatrixCost

variable {f g : (ι → ℝ) → ℝ} {c : ι → ℝ} {m n : ℝ}

lemma continuousOn (hf : MatrixCost f c m) : ContinuousOn f (Set.Icc 0 c) := by
  obtain ⟨Q, e⟩ := hf
  have hc : Continuous (mc m Q) := by unfold mc; fun_prop
  exact hc.continuousOn.congr e

lemma add (hf : MatrixCost f c m) (hg : MatrixCost g c n) :
    MatrixCost (fun x => f x + g x) c (m + n) := by
  obtain ⟨Q, e⟩ := hf
  obtain ⟨R, d⟩ := hg
  refine ⟨Q + R, fun x hx => ?_⟩
  dsimp only
  rw [e hx, d hx]
  simp only [mc, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma cube (hf : MatrixCost f c m) (hc : 0 ≤ c) : CubeCost f c := by
  obtain ⟨Q, e⟩ := hf
  refine ⟨(e (Set.left_mem_Icc.mpr hc)).trans (mc_zero ..), ?_⟩
  intro x y z hx hy hz h
  have hxy := (le_add_of_nonneg_right hz).trans h
  have hxz : x + z ≤ c := (add_le_add (le_add_of_nonneg_right hy) le_rfl).trans h
  have hyz : y + z ≤ c := (add_le_add (le_add_of_nonneg_left hx) le_rfl).trans h
  rw [e ⟨add_nonneg hx hy, hxy⟩, e ⟨add_nonneg hx hz, hxz⟩,
      e ⟨add_nonneg (add_nonneg hx hy) hz, h⟩,
      e ⟨hx, (le_add_of_nonneg_right hy).trans hxy⟩,
      e ⟨hy, (le_add_of_nonneg_left hx).trans hxy⟩,
      e ⟨hz, (le_add_of_nonneg_left hx).trans hxz⟩,
      e ⟨add_nonneg hy hz, hyz⟩]
  exact mc_cube ..

omit [Fintype ι] in
lemma smul_mem {x : ι → ℝ} (hx : x ∈ Set.Icc 0 c) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t • x ∈ Set.Icc 0 c :=
  ⟨smul_nonneg ht.1 hx.1, (smul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩

lemma eval (hf : MatrixCost f c m) {x : ι → ℝ} (hx : x ∈ Set.Icc 0 c)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (t • x) = m * (∑ i, x i) * t + (f x - m * ∑ i, x i) * t^2 := by
  obtain ⟨Q, e⟩ := hf
  rw [e (smul_mem hx ht), e hx]
  exact mc_smul ..

lemma eval_zero (hf : MatrixCost f c 0) (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (t • c) = f c * t^2 := by
  rw [hf.eval ⟨hc, le_rfl⟩ ht]
  simp

lemma eval_single (hf : MatrixCost f c m) (hc : 0 ≤ c) (i : ι)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (swapIn 0 (t • c) {i}) =
      m * c i * t + (f (swapIn 0 c {i}) - m * c i) * t^2 := by
  classical
  have hs : swapIn 0 c {i} ∈ Set.Icc 0 c :=
    ⟨swapIn_pred (P := fun _ r => 0 ≤ r) _ (fun _ => le_rfl) hc,
      swapIn_pred (P := fun j r => r ≤ c j) _ hc (fun _ => le_rfl)⟩
  have he : swapIn 0 (t • c) {i} = t • swapIn 0 c {i} := by
    funext j; by_cases hj : j = i <;> simp [swapIn, hj]
  rw [he, hf.eval hs ht]
  simp [swapIn]

lemma budget (hf : MatrixCost f c m) (hc : 0 ≤ c) {W H K D : ℝ}
    (width : W = m * ∑ i, c i)
    (diag : f c = H + K)
    (singles : ∑ i, f (swapIn 0 c {i}) ≤ W + (K + D))
    (err : |H - W| ≤ D) :
    Budget f c W H K D where
  toCubeCost := hf.cube hc
  nonneg := hc
  error := err
  diag ht := by rw [hf.eval ⟨hc, le_rfl⟩ ht, diag, ← width]; ring
  singles {t} ht := by
    simp_rw [fun i => hf.eval_single hc i ht]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← width]
    gcongr
    linarith only [singles]

end MatrixCost

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
