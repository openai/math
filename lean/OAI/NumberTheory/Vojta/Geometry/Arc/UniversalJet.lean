module

public import OAI.NumberTheory.Vojta.Geometry.Arc.FiltrationCriterion
public import OAI.NumberTheory.Vojta.Geometry.Arc.Flow

/-!
# Universal distribution jets and substitution images

We use the convention that level is zero-indexed (weight = level + 1),
and slots on each level are given first by the scale (index 0), then
by the distribution. `traj` gives coordinate trajectories.

In an adapted local basis, `image` gives the substitution in local
jet variables. We prove weighted homogeneity and triangularity on
linear parts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Jet
open HeightFiltration PowerSeries
open MvPolynomial (IsWeightedHomogeneous aeval)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}
local notation "C'" => MvPolynomial.C

section
variable (F : Type) [Field F] (N : ℕ)

def slot (i : Fin (r + 1)) : (Poly N (r + 1) F)⟦X⟧ :=
  mk fun n => if h : n < N then MvPolynomial.X (⟨n, h⟩, i) else 0

def input (i : Fin r) := slot F N i.succ

def scale (r : ℕ) : (Poly N (r + 1) F)⟦X⟧ := 1 + X * slot F N 0

lemma slot_coeff (i : Fin (r + 1)) {n : ℕ} (h : n < N) :
    coeff n (slot F N i) = MvPolynomial.X (⟨n, h⟩, i) := by
  rw [slot, coeff_mk, dite_eq_left h]

lemma scale_zero : coeff 0 (scale F N r) = 1 := by
  simp [scale]

lemma scale_succ {n : ℕ} (h : n < N) :
    coeff (n + 1) (scale F N r) = MvPolynomial.X (⟨n, h⟩, 0) := by
  simp [scale, coeff_succ_X_mul, slot_coeff F N _ h]

end

variable (N : ℕ) (E : Fin r → Derivation k F F)

/-- Universal coordinate series for a cone coordinate. -/
def traj (z : F) := scale F N r * Flow.run E (input F N) z

lemma traj_zero (z : F) : coeff 0 (traj N E z) = C' z := by
  rw [traj, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
    scale_zero, one_mul, Flow.start]
  rfl

lemma traj_succ (z : F) (n : ℕ) :
    coeff (n + 1) (traj N E z) =
      coeff (n + 1) (Flow.run E (input F N) z) +
      coeff n (slot F N 0 * Flow.run E (input F N) z) := by
  rw [traj, scale, add_mul, one_mul, mul_assoc, map_add, coeff_succ_X_mul]

omit [CharZero F] in
private lemma slot_product_hom (i : Fin (r + 1))
    (f : (Poly N (r + 1) F)⟦X⟧) (n : ℕ)
    (h : ∀ m ≤ n, IsWeightedHomogeneous wt (coeff m f) m) :
    IsWeightedHomogeneous wt (coeff n (slot F N i * f)) (n + 1) := by
  rw [coeff_mul]
  refine .sum _ _ _ fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [show n + 1 = (p.1 + 1) + p.2 by omega]
  apply MvPolynomial.IsWeightedHomogeneous.mul _ (h _ (by omega))
  rw [slot, coeff_mk]
  split
  · exact MvPolynomial.isWeightedHomogeneous_X F wt _
  · exact MvPolynomial.isWeightedHomogeneous_zero ..

private lemma run_hom (z : F) (n : ℕ) :
    IsWeightedHomogeneous wt (coeff n (Flow.run E (input F N) z)) n := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Flow.start]
      exact MvPolynomial.isWeightedHomogeneous_C wt _
    | succ n =>
      rw [Flow.step]
      exact (MvPolynomial.IsWeightedHomogeneous.sum _ _ (n + 1) (fun i _ =>
        slot_product_hom _ i.succ _ n fun m hm => ih m (by omega) _)).mul
        (MvPolynomial.isWeightedHomogeneous_C wt _)

lemma traj_hom (z : F) (n : ℕ) :
    IsWeightedHomogeneous wt (coeff n (traj N E z)) n := by
  cases n with
  | zero => rw [traj_zero]; exact MvPolynomial.isWeightedHomogeneous_C wt _
  | succ n =>
    rw [traj_succ]
    exact (run_hom ..).add (slot_product_hom _ _ _ _ (fun m _ => run_hom ..))

variable (b : Fin r → Fin r → F) (p : F)

/-- Variable transformation from generic to local inputs. `p` is the
pivot coordinate used to renormalize local trajectories; specifically
we arrange that a generic trajectory for z transforms to p times the
local trajectory for z/p. -/
def image (a : Fin N × Fin (r + 1)) : Poly N (r + 1) F :=
  Fin.cases
    (coeff (a.1.val + 1) (traj N E p⁻¹) * C' p)
    (fun i => ∑ j, coeff a.1.val (input F N j * Flow.run E (input F N) (b i j)))
    a.2

lemma image_zero (ℓ : Fin N) :
    image N E b p (ℓ, 0) = coeff (ℓ.val + 1) (traj N E p⁻¹) * C' p := rfl

lemma image_succ (ℓ : Fin N) (i : Fin r) :
    image N E b p (ℓ, i.succ) =
      ∑ j, coeff ℓ.val (input F N j * Flow.run E (input F N) (b i j)) := by
  simp [image]

lemma image_hom (a : Fin N × Fin (r + 1)) :
    IsWeightedHomogeneous wt (image N E b p a) (wt a) := by
  obtain ⟨ℓ, i⟩ := a
  induction i using Fin.cases with
  | zero =>
    rw [image_zero]
    exact (traj_hom ..).mul (MvPolynomial.isWeightedHomogeneous_C wt p)
  | succ i =>
    rw [image_succ]
    exact .sum _ _ _ fun j _ => slot_product_hom _ j.succ _ _ fun m _ => run_hom ..

-- Linear part at matching level picks up only the top slot times
-- the constant term of the flow.
private lemma slot_linear (z : F) (i j : Fin (r + 1)) (ℓ : Fin N) :
    (coeff ℓ.val (slot F N i * Flow.run E (input F N) z)).coeff (Finsupp.single (ℓ, j) 1) =
        if i = j then z else 0 := by
  rw [coeff_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single (ℓ.val, 0)]
  · dsimp
    rw [slot_coeff F N i ℓ.isLt, Flow.start, MvPolynomial.coeff_X_mul']
    by_cases hij : i = j
    · subst i
      simp [MvPolynomial.algebraMap_eq]
    · simp [hij]
  · rintro ⟨m, n⟩ h hne
    rw [Finset.mem_antidiagonal] at h
    dsimp at *
    have hm : m < N := by omega
    have hml : ℓ ≠ ⟨m, hm⟩ := by
      intro he
      have : ℓ.val = m := congrArg Fin.val he
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [slot_coeff F N i hm, MvPolynomial.coeff_X_mul']
    simp [Ne.symm hml]
  · simp

private lemma input_linear (z : F) (i : Fin r) (j : Fin (r + 1)) (ℓ : Fin N) :
    (coeff ℓ.val (input F N i * Flow.run E (input F N) z)).coeff (Finsupp.single (ℓ, j) 1) =
        if i.succ = j then z else 0 :=
  slot_linear N E z i.succ j ℓ

lemma image_diag (hp : p ≠ 0) (ℓ : Fin N) (i : Fin (r + 1)) :
    (image N E b p (ℓ, i)).coeff (Finsupp.single (ℓ, i) 1) =
      (Fin.cons 1 (fun j => b j j) : Fin _ → F) i := by
  induction i using Fin.cases with
  | zero =>
    rw [image_zero, Fin.cons_zero, mul_comm, MvPolynomial.coeff_C_mul,
      traj_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, slot_linear,
      Flow.step, MvPolynomial.algebraMap_eq, mul_comm _ (C' _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp [input_linear, hp]
  | succ i =>
    rw [image_succ, MvPolynomial.coeff_sum]
    simp [input_linear]

lemma image_tri (hb : ∀ i j, j < i → b i j = 0)
    (ℓ : Fin N) (i j : Fin (r + 1)) (hji : j < i) :
    (image N E b p (ℓ, i)).coeff (Finsupp.single (ℓ, j) 1) = 0 := by
  induction i using Fin.cases with
  | zero => simp at hji
  | succ i =>
    rw [image_succ, MvPolynomial.coeff_sum]
    induction j using Fin.cases with
    | zero => simp [input_linear]
    | succ j => simpa [input_linear] using hb i j (by simpa using hji)

/-- Transformation law: a coordinate trajectory is expressed on
normalized coordinates after substitution. -/
lemma transport (hp : p ≠ 0) (D : Fin r → Derivation k F F)
    (hE : ∀ j z, E j z = ∑ i, b i j * D i z)
    (z : F) (n : ℕ) (hn : n ≤ N) :
    aeval (image N E b p) (coeff n (traj N D z)) =
      C' p * coeff n (traj N E (z / p)) := by
  let φ : Poly N (r + 1) F →ₐ[F] Poly N (r + 1) F := aeval (image N E b p)
  have hφ a : φ.toRingHom (MvPolynomial.X a) = image N E b p a :=
    MvPolynomial.aeval_X (R := F) ..
  have hs (m : ℕ) (hm : m ≤ n) :
      coeff m (map φ.toRingHom (scale F N r)) =
      coeff m (C (C' p) * traj N E p⁻¹) := by
    rw [coeff_map, coeff_C_mul]
    cases m with
    | zero =>
      rw [scale_zero, map_one, traj_zero, ← map_mul, mul_inv_cancel₀ hp, map_one]
    | succ m =>
      rw [scale_succ _ _ (by omega), hφ, image_zero, mul_comm]
  change φ.toRingHom _ = _
  rw [← coeff_map, ← coeff_C_mul, traj, traj, div_eq_inv_mul, map_mul,
    map_mul (Flow.run E _), ← mul_assoc (scale F N r), ← traj, ← mul_assoc, Flow.map_run]
  refine Flow.coeff_mul_congr hs fun m hm => ?_
  refine Flow.change_frame _ _ _ _ b hE N ?_ z m (hm.trans hn)
  intro i j hj
  rw [coeff_map, input, slot_coeff _ _ _ hj, hφ, image_succ, map_sum]

end OAI.NumberTheory.Vojta.Geometry.Arc.Jet
