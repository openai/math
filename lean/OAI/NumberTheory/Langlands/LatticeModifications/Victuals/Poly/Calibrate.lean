module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Result
public import OAI.NumberTheory.Langlands.AG.ProperDescent
public import OAI.NumberTheory.Langlands.AG.RealCoeff
import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Realize

/-!
# Realization with calibrated degrees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG _root_.CategoryTheory Space QC
variable {k : Type} [Field k]

variable {A : CommAlgCat.{0} k} {X Y : Space k} {I : Type} [Fintype I]
variable (L : I → Slot X)
variable (f : X ⟶ Y)

/-- Positive rational. -/
def Live (x : ℝ) : Prop := 0 < x ∧ ∃ q : ℚ, x = q

private lemma denominator {x : ℝ} (hx : Live x) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, x * d = a := by
  obtain ⟨pos, q, rfl⟩ := hx
  have qpos : 0 < q := by exact_mod_cast pos
  refine ⟨_, q.den_pos, q.num.toNat, ?_⟩
  rw [← Int.cast_natCast (R := ℝ) q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr qpos.le)]
  exact_mod_cast Rat.mul_den_eq_num _

private lemma denominators {x : I → ℝ} (hx : ∀ i, Live (x i)) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : I → ℕ, ∀ i, 0 < a i ∧ x i * d = a i := by
  choose d pos n h using fun i => denominator (hx i)
  let D := ∏ i, d i
  have p : 0 < D := Finset.prod_pos fun i _ => pos i
  refine ⟨D, p, ?_⟩
  have ex i : ∃ a : ℕ, 0 < a ∧ x i * D = a := by
    obtain ⟨k, e⟩ : d i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have g : x i * D = ((n i * k : ℕ) : ℝ) := by
      rw [e, Nat.cast_mul, ← mul_assoc, h, Nat.cast_mul]
    exact ⟨_, Nat.cast_pos (α := ℝ) |>.mp (g ▸ mul_pos (hx i).1 (by exact_mod_cast p)), g⟩
  exact Classical.skolem.mp ex

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

include p in
theorem calibrate [Infinite k] [ProperDescent k]
    (hy : IsAffine Y) (h : UniversallyClosed f) (seen : Seen L f)
    (M : Line X) (s : M.sheaf.Sec)
    (g : I → ℝ) (b : ℝ) (pg : ∀ i, Live (g i)) (pb : Live b)
    (cls : b • RealCoeff.of M.cls = ∑ i, g i • RealCoeff.of (L i).line.cls) :
    ∃ (ρ : ℝ) (n : I → ℕ) (d : ℕ) (P : Form Y (Key L)),
      Live ρ ∧ (∀ i, ρ * n i = g i) ∧ ρ * d = b ∧ Realizes L f M s n d P := by
  let x := fun i : Option I => i.elim b g
  obtain ⟨D, pd, m, hm⟩ := denominators (x := x) (by rintro (_|i); exact pb; exact pg i)
  let d := m none
  let n := fun i => m (some i)
  have cls' : RealCoeff.of (d • M.cls) = RealCoeff.of (∑ i, n i • (L i).line.cls) := by
    apply_fun ((D : ℝ) • ·) at cls
    simp only [map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [← show b * D = d from (hm none).2, mul_comm b, mul_smul, cls, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul, mul_comm, show g i * D = n i from (hm (some i)).2]
  obtain ⟨k, pk, e⟩ := RealCoeff.of_eq_of.mp cls'
  rw [← mul_smul, Finset.smul_sum] at e
  simp_rw [← mul_smul] at e
  obtain ⟨r, pr, Q, hQ⟩ := realize_clear f p hy h seen M s
    (fun i => k * n i) (fun i => Nat.mul_pos pk (hm (some i)).1)
    (k * d) (Nat.mul_pos pk (hm none).1) e
  let den : ℝ := k * (D : ℝ) * r
  have denpos : 0 < den := by unfold den; positivity
  let ρ := den⁻¹
  have hr : Live ρ := by
    refine ⟨inv_pos.mpr denpos, ((k : ℚ) * D * r)⁻¹, ?_⟩
    push_cast
    rfl
  have eq (i) : ρ * ((k * m i * r : ℕ) : ℝ) = x i := by
    apply (inv_mul_eq_iff_eq_mul₀ denpos.ne').mpr
    rw [Nat.cast_mul, Nat.cast_mul, ← (hm i).2]
    unfold den
    ac_rfl
  exact ⟨ρ, _, _, Q, hr, fun i => eq (some i), eq none, hQ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
