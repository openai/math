module

public import OAI.NumberTheory.Langlands.Transverse.Cell
public import OAI.NumberTheory.Langlands.Transverse.Cauchy
public import OAI.NumberTheory.Langlands.BiproRat
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

/-- Our mixing matrix. -/
def mixing (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of cauchy

theorem mixing_iso (n : ℕ) :
    ∃ M, M * mixing n = 1 ∧ mixing n * M = 1 := by
  have h := mds_cauchy (Function.injective_id (α := Fin n))
    inferInstance Finset.univ (le_of_eq (Finset.card_univ))
  let I : Matrix (Fin n) (Fin n) ℚ := 1
  let M := Matrix.of fun i => (h (I i)).choose
  have hl : M * mixing n = 1 :=
    Matrix.ext fun i j => (h (I i)).choose_spec j (Finset.mem_univ _)
  have hr : mixing n * M.transpose = 1 := by
    have hs : (mixing n).transpose = mixing n := Matrix.ext fun _ _ => cauchy_comm _ _
    rw [← hs, ← Matrix.transpose_mul, hl, Matrix.transpose_one]
  have e : M = M.transpose := left_inv_eq_right_inv hl hr
  exact ⟨M, hl, e.symm ▸ hr⟩

variable {C : Ac}

def mix [QLinear C] (X : C) (n : ℕ) :
    IsoA (bipro (fun _ : Fin n => X)) (bipro (fun _ : Fin n => X)) where
  hom := bipro.scalar X (mixing n)
  inv := bipro.scalar X (mixing_iso n).choose
  hom_inv := by rw [← bipro.scalar_mul, (mixing_iso n).choose_spec.1, bipro.scalar_one]
  inv_hom := by rw [← bipro.scalar_mul, (mixing_iso n).choose_spec.2, bipro.scalar_one]

variable [Tensor C]

/-- The spectator object. N is a free normalizer to adjust its mass. -/
abbrev battery (X N : C) (n : ℕ) : C :=
  bipro (fun _ : Fin n => cell X N (n-1))

def seatAll (X N : C) (n : ℕ) :
    IsoA (X ⊗ₒ battery X N n) (bipro (fun _ : Fin n => cell X N n)) :=
  ((tLeft X).biproIso (fun _ : Fin n => cell X N (n-1))).trans
    (bipro.iso (seat X N))

variable [QLinear C]

/-- The scatter matrix: move X to slot i on each copy, then mix copies. -/
def scatter (X N : C) (n : ℕ) :
    IsoA (X ⊗ₒ battery X N n) (bipro (fun _ : Fin n => cell X N n)) :=
  (seatAll X N n).trans (mix _ n)

variable {κ : Type*} [Finite κ] {n : ℕ}

/-- Projection to any chosen rows. -/
def readout (X N : C) (e : κ → Fin n) :
    Mor (X ⊗ₒ battery X N n) (bipro (fun _ : κ => cell X N n)) :=
  (scatter X N n).hom ≫ₐ bipro.lift (fun i => bipro.proj _ (e i))

theorem readout_proj (X N : C) (e : κ → Fin n) (i) :
    readout X N e ≫ₐ bipro.proj _ i =
      (scatter X N n).hom ≫ₐ bipro.proj _ (e i) := by
  rw [readout, Mor.seq_assoc, bipro.lift_proj]

end OAI.NumberTheory.Langlands.Transverse

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

def noise (n : ℕ) (θ : ℝ) : ℝ :=
  √(θ * (1 - θ) / n) / 2

/-- Finite projection estimate (P1 mixed:polynomial; calculus:projectionbound).
Projects at any threshold θ r(X); thus given balance with defect η at that threshold,
the kernel length costs η plus
`|X| * ((θ - k/n)₊ + noise n θ)`, all multiplied by battery mass. -/
class FiniteAPI : Prop where
  projection : ∀ {C : Ac.{0}} [Tensor C] [QLinear C]
    {r : C → ℝ}, Weighting r →
    ∀ (X N : C) {n : ℕ}, 0 < n →
      ∀ {κ : Type} [Fintype κ] {e : κ → Fin n}, Function.Injective e →
        ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
          Projects r (readout X N e) (θ * r X)
            (r X * (max (θ - Fintype.card κ / n) 0 + noise n θ))

theorem noise_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ noise n θ :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem noise_le (n : ℕ) (θ : ℝ) : noise n θ ≤ 1 / (4 * √n) := by
  have hx : θ * (1 - θ) ≤ (1 / 2 : ℝ)^2 := by
    linarith [sq_nonneg (θ - 1/2)]
  have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hx (Nat.cast_nonneg n))
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by norm_num)] at h
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [div_mul_eq_div_div]
  ring

namespace Weighting

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ}

theorem cell_mass (hr : Weighting r) (X N : C) (n : ℕ) :
    r (cell X N n) = r X ^ n * r N := by
  induction n with
  | zero => simp only [cell, pow_zero, one_mul]
  | succ n ih => rw [cell, hr.mul, ih, pow_succ]; ring

theorem battery_mass (hr : Weighting r) (X N : C) (n : ℕ) :
    r (battery X N n) = n * r X ^ (n-1) * r N := by
  rw [battery, hr.copies, hr.cell_mass, Fintype.card_fin, mul_assoc]

theorem cell_share (hr : Weighting r) (X N : C) {n : ℕ} (hn : 0 < n) :
    r (cell X N n) = r X / n * r (battery X N n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cell, hr.mul, hr.cell_mass, hr.battery_mass, Nat.succ_sub_one]
  have : (↑(n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem output_mass (hr : Weighting r) (X N : C) {n : ℕ} (hn : 0 < n)
    (κ : Type) [Fintype κ] :
    r (bipro (fun _ : κ => cell X N n)) =
      r X * (Fintype.card κ / n) * r (battery X N n) := by
  rw [hr.copies, hr.cell_share X N hn]
  ring

end Weighting

end OAI.NumberTheory.Langlands.Transverse

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] [QLinear C] {r : C → ℝ} {X : C}
  {P : PP C} {T : TensorPP P.toRawPP} {L : P.Length}

/-- P1 calculus:projectionbound, before division. -/
theorem readout_bound [FiniteAPI] (hw : Weighting r) (h : Eval r T L)
    (N : C) {n : ℕ} (hn : 0 < n)
    {κ : Type} [Fintype κ] {e : κ → Fin n} (he : Function.Injective e)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {D : P.pred X} (hd : L D = scale L * (θ * r X))
    (hb : Balanced r T L D (θ * r X) 0) :
    let x := L (P.map (readout X N e) (T.cyl (battery X N n) D))
    let m := scale L * r X * r (battery X N n)
    let t := min θ (Fintype.card κ / n)
    m * (t - noise n θ) ≤ x ∧ x ≤ m * t := by
  have hj := (FiniteAPI.projection hw X N hn he hθ hθ').image h hb

  rw [hd] at hj
  dsimp only
  rcases le_total θ (Fintype.card κ / n) with hk | hk
  · rw [max_eq_right (sub_nonpos.mpr hk)] at hj
    rw [min_eq_left hk]
    refine ⟨le_trans (le_of_eq ?_) hj, (h.map_le _ _).trans ?_⟩
    · ring
    · rw [h.cyl, hd]; linear_combination
  · rw [max_eq_left (sub_nonneg.mpr hk)] at hj
    rw [min_eq_right hk]
    refine ⟨le_trans (le_of_eq ?_) hj, (h.upper _).trans ?_⟩
    · ring
    · rw [hw.output_mass X N hn]; linear_combination

end OAI.NumberTheory.Langlands.Transverse
