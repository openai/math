module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Matrix
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.ArithmeticGeometry.Langlands.Word.Structure
public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Regular matrix representation via an integral basis
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Module Matrix
open scoped Matrix.Norms.Elementwise Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]
variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable [NormedAlgebra ℚ_[p] L]

abbrev Q := Fin (absDegree L)

def seed : Q L → L := fun r => Word.generators L r

def mix (a : Q L → ℤ) : integers L := ∑ i, a i • Word.generators L i

lemma rc : (resChar L).val = p := by
  have : resChar L = ⟨p, Fact.out⟩ := by
    erw [resChar_eq_iff]
    change ‖(p:L)‖ < 1
    rw [←map_natCast (algebraMap ℚ_[p] L), norm_algebraMap'', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact congrArg Subtype.val this

set_option backward.isDefEq.respectTransparency.types false in
lemma mix_val (a : Q L → ℤ) : (mix L a : L) = ∑ i, a i • seed L i := by
  simp [mix, seed]

lemma mix_dense {x : L} (hx : ‖x‖ ≤ 1) :
    ∃ a : ℕ → Q L → ℤ, Tendsto (fun n => (mix L (a n) : L)) atTop (𝓝 x) := by
  choose a ha using fun n => Word.exists_coeffs L n (Word.mk n ⟨x, hx⟩)
  refine ⟨a, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (g:=fun n => (((resChar L).val:ℝ) ^ n)⁻¹) (fun _ => norm_nonneg _) ?_ ?_)⟩
  · intro n
    exact Word.mk_eq.mp (ha n)
  · exact (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (resChar L).property.one_lt)).inv_tendsto_atTop

lemma span : ⊤ ≤ Submodule.span ℚ_[p] (Set.range (seed L)) := by
  have := LocalFld.finiteDimensional ℚ_[p] L
  refine (Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩).ge
  filter_upwards [Metric.closedBall_mem_nhds 0 zero_lt_one] with x hx
  obtain ⟨a, ha⟩ := mix_dense L (mem_closedBall_zero_iff.mp hx)
  refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto ha ?_
  filter_upwards with i
  rw [mix_val]
  exact Submodule.sum_mem _ fun j _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _

def basis : Basis (Q L) ℚ_[p] L :=
  basisOfTopLeSpanOfCardEqFinrank (seed L) (span p L)
    ((Fintype.card_fin _).trans (absDegree_eq_padic_finrank p L))

lemma basis_apply (i) : basis p L i = seed L i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) i

lemma coord_mix (a : Q L → ℤ) (i) : (basis p L).coord i (mix L a : L) = a i := by
  simp only [mix_val, ←basis_apply p L, map_sum, map_zsmul]
  simp [Basis.coord_apply, Finsupp.single_apply]

lemma ct (i) : Continuous ((basis p L).coord i) := by
  have := LocalFld.finiteDimensional ℚ_[p] L
  exact LinearMap.continuous_of_finiteDimensional _

lemma norm_coord {x : L} (hx : ‖x‖ ≤ 1) (i) : ‖(basis p L).coord i x‖ ≤ 1 := by
  obtain ⟨a, h⟩ := mix_dense L hx
  refine le_of_tendsto ((ct p L i).continuousAt.tendsto.comp h).norm ?_
  filter_upwards with n
  rw [Function.comp_apply, coord_mix]
  exact Padic.norm_int_le_one _

def reg := Algebra.leftMulMatrix (basis p L)

lemma reg_apply (x : L) (i j) :
    reg p L x i j = (basis p L).coord i (x * seed L j) := by
  rw [reg, Algebra.leftMulMatrix_eq_repr_mul, Basis.coord_apply, basis_apply]

lemma reg_safe {x : L} (hx : ‖x‖ ≤ 1) (i j) : ‖reg p L x i j‖ ≤ 1 := by
  rw [reg_apply]
  refine norm_coord p L ?_ i
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (Word.generators L j).property

lemma approx_reg {x : L} (hx : ‖x‖ ≤ 1) (j) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ a, Word.Red (x * seed L j) (Word.mk n (mix L a)) ∧
      ∀ i, ‖(a i : ℚ_[p]) - reg p L x i j‖ ≤ ε := by
  have h : ‖x * seed L j‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (Word.generators L j).property
  obtain ⟨a, t⟩ := mix_dense L h
  have g (i) : ∀ᶠ k in atTop, ‖(a k i : ℚ_[p]) - reg p L x i j‖ ≤ ε := by
    filter_upwards [((ct p L i).continuousAt.tendsto.comp t).eventually
      (Metric.closedBall_mem_nhds _ he)] with k hk
    simpa only [Function.comp_apply, Metric.mem_closedBall, dist_eq_norm, coord_mix, reg_apply] using hk
  have hp : 0 < (resChar L).val := (resChar L).prop.pos
  have hp' : 0 < (((resChar L).val : ℝ) ^ n)⁻¹ := by positivity
  obtain ⟨k, hk, hk'⟩ := ((eventually_all.mpr g).and
    (t.eventually (Metric.closedBall_mem_nhds _ hp'))).exists
  refine ⟨a k, ⟨⟨_, h⟩, rfl, Eq.symm (Word.mk_eq.mpr ?_)⟩, hk⟩
  rw [←dist_eq_norm]
  exact hk'

variable {L} {I : Type} [Fintype I] [DecidableEq I]

abbrev Cells (I : Type) (L : Type) [NontriviallyNormedField L] := I × Q L

def fine : Matrix I I L →ₐ[ℚ_[p]] Matrix (Cells I L) (Cells I L) ℚ_[p] :=
  (compAlgEquiv ..).toAlgHom.comp (reg p L).mapMatrix

lemma fine_apply (A : Matrix I I L) (i j) :
    fine p A i j = reg p L (A i.1 j.1) i.2 j.2 := rfl

lemma fine_norm {A : Matrix I I L} (h : ‖A‖ ≤ 1) : ‖fine p A‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun _ _ =>
    reg_safe p L ((norm_entry ..).trans h) _ _

lemma fine_approx {A : Matrix I I L} (h : ‖A‖ ≤ 1) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Matrix (Cells I L) (Cells I L) ℤ,
      ‖D.map (Int.castRingHom ℚ_[p]) - fine p A‖ ≤ ε ∧
      ∀ i j k, Word.Red (A i j * seed L k) (Word.mk n (mix L fun s => D (i, s) (j, k))) := by
  choose d hd bd using fun i j k => approx_reg p L ((norm_entry A i j).trans h) k n he
  exact ⟨of (fun i j => d i.1 j.1 j.2 i.2), (Matrix.norm_le_iff he.le).mpr
    (fun i j => bd _ _ _ _), hd⟩

variable (L)

def unspool0 (p : ℕ) (e : (resChar L).val = p) (n) :
    (Q L → ZMod (p ^ n)) ≃+ Word L n :=
  e ▸ (Word.coordEquiv L n).symm.toAddEquiv

private lemma unspool0_cast (p : ℕ) (e : (resChar L).val = p) (n) (a : Q L → ℤ) :
    unspool0 L p e n (fun i => a i) = Word.mk n (mix L a) := by
  subst p
  apply (Word.coordEquiv L n).injective
  rw [mix, Word.coordEquiv_mk_sum]
  exact LinearEquiv.apply_symm_apply ..

def unspool := unspool0 L p (rc p L)

lemma unspool_cast (n) (a : Q L → ℤ) : unspool p L n (fun i => a i) = Word.mk n (mix L a) :=
  unspool0_cast ..

lemma unspool_reduce {m n} (h : m ≤ n) (x) : Word.reduce h (unspool p L n x) =
    unspool p L m (fun i => ZMod.castHom (pow_dvd_pow p h) _ (x i)) := by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  rw [←funext ha, unspool_cast, Word.reduce_mk]
  simp only [map_intCast, unspool_cast]

lemma red_seed (n) (i) :
    Word.Red (seed L i) (unspool p L n (Pi.single i 1)) := by
  let a : Q L → ℤ := Pi.single i 1
  have : Pi.single i 1 = (fun j => (a j : ZMod (p ^ n))) := by
    funext j
    simp [a, Pi.single_apply]
  rw [this, unspool_cast]
  refine ⟨_, ?_, rfl⟩
  simp [mix_val, a, Pi.single_apply]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume
