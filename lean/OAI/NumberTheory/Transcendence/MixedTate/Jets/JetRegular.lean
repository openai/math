module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JetBasic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic

/-! Jets as an affine space. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Jet

open Groups

variable {ι : Type} {r : ℕ}

theorem zInducing_vec : ZInducing (vec (ι := ι) (r := r)) := rfl

theorem regular_vec : Regular (vec (ι := ι) (r := r)) := zInducing_vec.regular

instance [Finite ι] : Affine (Jet ι r) :=
  zInducing_vec.affine vec_injective (by rw [vec_bijective.2.range_eq]; exact zClosed_univ)

theorem equivariant_vec : EquivariantOver ℚ (vec (ι := ι) (r := r)) :=
  fun σ _ z => funext fun d => (coeff_twist d.val σ z).symm

instance : RationalFrame (Jet ι r) :=
  zInducing_vec.rationalFrame equivariant_vec

instance : TwistAdd (Jet ι r) := ⟨fun σ => map_add (twistHom σ)⟩
instance : TwistMul (Jet ι r) := ⟨fun σ => map_mul (twistHom σ)⟩

theorem regular_coeff (d : ι →₀ ℕ) : Regular (coeff (r := r) d) := by
  by_cases h : d.degree ≤ r
  · exact regular_vec.apply ⟨d,h⟩
  · exact regular_const.congr fun z => (coeff_eq_zero h z).symm

theorem regular_iff {Y : Type} [Preaffine Y] {f : Y → Jet ι r} : Regular f ↔
    ∀ d : ι →₀ ℕ, d.degree ≤ r → Regular (fun y => coeff d (f y)) :=
  ⟨fun h d _ => (regular_coeff d).comp h, fun h =>
    zInducing_vec.regular_iff.mpr (regular_pi fun d => h d.val d.property)⟩

instance : RegularAdd (Jet ι r) := ⟨regular_iff.mpr fun d _ =>
  (((regular_coeff d).comp regular_fst).add
    ((regular_coeff d).comp regular_snd)).congr fun _ => (map_add _ _ _).symm⟩

instance : RegularNeg (Jet ι r) := ⟨regular_iff.mpr fun d _ =>
  (regular_coeff d).neg.congr fun _ => (map_neg _ _).symm⟩

instance : RegularSMul ℂ (Jet ι r) := ⟨regular_iff.mpr fun d _ =>
  (regular_fst.smul ((regular_coeff d).comp regular_snd)).congr fun _ => (map_smul _ _ _).symm⟩

instance : RegularMul (Jet ι r) := by
  classical
  constructor
  apply regular_iff.mpr
  intro d hd
  simp only [coeff_mul hd]
  exact regular_finsetSum _ fun _ _ =>
    ((regular_coeff _).comp regular_fst).mul ((regular_coeff _).comp regular_snd)

theorem regular_constant : Regular (constant (ι := ι) (r := r)) :=
  (regular_coeff 0).congr coeff_zero

theorem regular_algebraMap : Regular (algebraMap ℂ (Jet ι r)) :=
  (regular_id.smul regular_const).congr fun _ => (Algebra.algebraMap_eq_smul_one _).symm

theorem regular_trunc {s} (h : s ≤ r) : Regular (trunc (ι := ι) h) :=
  regular_iff.mpr fun d hd => (regular_coeff d).congr fun _ => (coeff_trunc h hd _).symm

theorem regular_linear [Finite ι] {V : Type} [AddCommMonoid V] [Module ℂ V]
    [Preaffine V] [RegularAdd V] [RegularSMul ℂ V] (f : Jet ι r →ₗ[ℂ] V) :
    Regular f := by
  classical
  have := Fintype.ofFinite (Keys ι r)
  let b (d : Keys ι r) : Jet ι r := linearEquiv.symm (Pi.single d 1)
  have h : Regular (fun x => ∑ d, vec x d • f (b d)) :=
    regular_finsetSum _ fun d _ => (regular_vec.apply d).smul regular_const
  refine h.congr fun x => ?_
  simp only [← map_smul, ← map_sum]
  congr 1
  apply linearEquiv.injective
  simp only [map_sum,map_smul,b,LinearEquiv.apply_symm_apply]
  funext d; simp [Pi.single_apply]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Jet
