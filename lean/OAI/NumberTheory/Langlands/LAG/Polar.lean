module

public import OAI.NumberTheory.Langlands.LAG.Group
public import Mathlib.Analysis.Matrix.PosDef
import OAI.NumberTheory.Langlands.LAG.Torus
import Mathlib.Analysis.Real.Cardinality

/-!
# Positive fourth roots and unitary phase generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Matrix Set

variable {ι : Type*} [Fintype ι]
open scoped ComplexConjugate

section Torus
variable (d : ι → ℝ)

private def arc (t : ℂ) : ι → ℂˣ :=
  fun i => Units.mk0 (Complex.exp (d i * t)) (Complex.exp_ne_zero _)

private def freq (z : ι → ℤ) : ℝ := ∑ i, z i * d i

private lemma one_iff (t : ℂ) (z : ι → ℤ) :
    (∏ i, arc d t i ^ z i) = 1 ↔ Complex.exp (freq d z * t) = 1 := by
  rw [← (show Function.Injective (Units.coeHom ℂ) from fun _ _ => Units.ext).eq_iff,
    map_prod, map_one]
  simp only [freq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Finset.sum_mul, mul_assoc, Complex.exp_sum, Complex.exp_int_mul]
  simp [arc]

private lemma arc_zClosure (t : ℂ) :
    arc d t ∈ zClosure ℂ (range fun n : ℕ => (arc d 1) ^ n) := by
  apply mem_zClosure_pow
  intro z
  rw [one_iff, mul_one, ← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff,
    one_iff]
  rintro hz
  simp [hz]

private lemma phase_zClosure :
    ∃ r : ℝ, ∀ t, arc d t ∈ zClosure ℂ (range fun n : ℕ =>
      (arc d (r * Complex.I)) ^ n) := by
  let bad : ((ι → ℤ) × ℤ) → ℝ := fun (z,n) => (n * (2 * Real.pi)) / freq d z
  have hn : ¬ Function.Surjective bad := by
    intro h
    exact not_countable h.countable
  obtain ⟨r, hr⟩ := not_forall.mp hn
  refine ⟨r, fun t => mem_zClosure_pow _ _ (fun z => ?_)⟩
  rw [one_iff, one_iff, Complex.exp_eq_one_iff]
  rintro ⟨n, en⟩
  have e : r * freq d z = n * (2 * Real.pi) := by
    rw [mul_comm, ← Complex.ofReal_inj]
    push_cast
    exact mul_right_cancel₀ Complex.I_ne_zero (by simpa only [mul_assoc] using en)
  have h : freq d z = 0 := by
    by_contra h
    exact hr ⟨(z,n), ((eq_div_iff h).mpr e).symm⟩
  simp [h]

omit [Fintype ι]
private lemma arc_star (t : ℂ) : star (arc d t) = arc d (conj t) := by
  funext i
  apply Units.ext
  change conj (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma arc_mul (t s : ℂ) : arc d t * arc d s = arc d (t+s) := by
  ext i
  simp [arc, mul_add, Complex.exp_add]

private lemma arc_zero : arc d 0 = 1 := by ext; simp [arc]

end Torus

variable [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

section Stage
variable (u : unitary (Matrix ι ι ℂ))
private abbrev tw := Unitary.conjStarAlgAut ℂ Mat u

private def place : (ι → ℂˣ) →* Matˣ :=
  MonoidHom.toHomUnits {
    toFun x := tw u (Matrix.diagonal (fun i => (x i).val))
    map_one' := by simp
    map_mul' x y := by rw [← map_mul, diagonal_mul_diagonal]; rfl
  }

private lemma place_star (x) : star (place u x) = place u (star x) := by
  apply Units.ext
  change star (tw u (Matrix.diagonal _)) = tw u (Matrix.diagonal _)
  rw [← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  rfl

private lemma place_regular : Regular ℂ (place u) := by
  apply (regular_units_hom_iff ..).mpr
  change Regular ℂ (fun x : ι → ℂˣ =>
    u.1 * Matrix.diagonal (fun i => (x i).val) * star u.1)
  apply Regular.mul _ regular_const
  apply regular_const.mul
  rw [regular_matrix_iff]
  intro i j
  by_cases e : i = j
  · subst j
    simp only [diagonal_apply_eq]
    fun_prop
  · simp only [diagonal_apply_ne _ e]
    fun_prop

private lemma place_zClosure {x y}
    (h : x ∈ zClosure ℂ (range fun n : ℕ => y ^ n)) :
    place u x ∈ zClosure ℂ (range fun n : ℕ => (place u y) ^ n) := by
  refine (place_regular u).mapsTo_zClosure ?_ h
  rintro _ ⟨n,rfl⟩
  exact ⟨n, (map_pow _ _ _).symm⟩

end Stage

open scoped ComplexOrder in
private lemma spectral (g : Matˣ) : ∃ d u, star g * g = place u (arc d 1) := by
  have hi : Function.Injective g.val.mulVec :=
    fun x y e => by
      simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using congrArg (g⁻¹).val.mulVec e
  have hp : (star g * g).val.PosDef := by
    change (g.valᴴ * g.val).PosDef
    simpa only [mul_one] using PosDef.one.conjTranspose_mul_mul_same hi
  let h := hp.isHermitian
  refine ⟨fun i => Real.log (h.eigenvalues i), h.eigenvectorUnitary, Units.ext ?_⟩
  refine h.spectral_theorem.trans (congrArg (tw _) (congrArg Matrix.diagonal ?_))
  funext i
  change (h.eigenvalues i : ℂ) = Complex.exp _
  rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (hp.eigenvalues_pos i)]

/-- A fourth root and a phase in the closure of the cyclic monoid of `star g * g`;
the phase also generates the root there. -/
lemma polar_arc (g : Matˣ) :
    ∃ a u : Matˣ, star a = a ∧ a ^ 4 = star g * g ∧ star u * u = 1 ∧
      u ∈ zClosure ℂ (range fun n : ℕ => (star g * g) ^ n) ∧
      a ∈ zClosure ℂ (range fun n : ℕ => u ^ n) := by
  obtain ⟨d, v, e⟩ := spectral g
  obtain ⟨r, h⟩ := phase_zClosure d
  rw [e]
  exact ⟨place v (arc d (1/4)), place v (arc d (r * Complex.I)),
    by rw [place_star, arc_star]; simp [map_ofNat],
    by rw [← map_pow, show 4 = 2*2 from rfl, pow_mul, sq, sq, arc_mul, arc_mul]; norm_num,
    by rw [place_star, ← map_mul, arc_star, arc_mul]; simp [arc_zero],
    place_zClosure _ (arc_zClosure ..), place_zClosure _ (h _)⟩

end OAI.NumberTheory.Langlands.LAG
