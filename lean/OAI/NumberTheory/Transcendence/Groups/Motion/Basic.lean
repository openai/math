module

public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs
import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Transport of residual motion

Motion can be transported along polynomial maps over ℚ, e.g. for rational change of
basis, provided image is large enough and one controls integrality. We also specialize
a witness to polynomial nonvanishing on a model point. These are steps toward getting
motion criteria via dominance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial Filter Arith.Local

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {S : Set Nat.Primes} {A : Type}
    {G : Subgroup (GL m ℂ)} {H : Subgroup (GL n ℂ)}
    {ρ : ↥S × A → GL m ℂ}

/-- Matrix entry coordinates (without inverse). -/
abbrev glValues {R : Type*} [CommRing R] (g : GL n R) : n × n → R :=
  fun ij => g.val ij.1 ij.2

lemma aeval_glValues_map_int {R T : Type*} [CommRing R] [CommRing T]
    [a : Algebra ℤ R] [b : Algebra ℤ T]
    (u : R →+* T) (x : GL n R) (f : MvPolynomial (n × n) ℤ) :
    aeval (glValues (GeneralLinearGroup.map u x)) f = u (aeval (glValues x) f) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  cases Subsingleton.elim b (Ring.toIntAlgebra T)
  exact (comp_aeval_apply (glValues x) u.toIntAlgHom f).symm

lemma exists_pull_glValues (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (f : MvPolynomial (n × n) ℤ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ r : MvPolynomial (m × m) ℤ,
      ∀ x, aeval (glValues x) r = d * aeval (glValues (F x)) f := by
  obtain ⟨Q, hQ⟩ := hpoly
  obtain ⟨d, hd, r, hr⟩ := clear_poly_denoms_int
    (aeval Q (MvPolynomial.map (algebraMap ℤ ℚ) f))
  refine ⟨d, hd, r, fun x => ?_⟩
  rw [← aeval_map_algebraMap ℚ, hr, _root_.map_mul, _root_.map_intCast,
    comp_aeval_apply, aeval_map_algebraMap]
  rw [funext (hQ x)]

lemma Motion.map (h : Motion G S ρ) (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (hdom : ∀ f : MvPolynomial (n × n) ℤ,
      (∃ g ∈ H, aeval (glValues g) f ≠ 0) → ∃ x ∈ G, aeval (glValues (F x)) f ≠ 0)
    (hlift : ∀ᶠ p : S in cofinite,
      ∀ x : GL m ℤ_[p.val.val], ∃ y : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) y = F (GeneralLinearGroup.map (stdEmbInt _) x)) :
    Motion H S (F ∘ ρ) := by
  intro f hf
  obtain ⟨d, hd, r, hr⟩ := exists_pull_glValues F hpoly f
  obtain ⟨x, hx, hFx⟩ := hdom f hf
  have : aeval (glValues x) r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hFx
  obtain ⟨K, hK, hρ⟩ := h r ⟨x, hx, this⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlift, hρ] with p hlift hp σ
  obtain ⟨a, g, hg, hu⟩ := hp σ
  obtain ⟨y, hy⟩ := hlift g
  refine ⟨a, y, hy.trans (congrArg F hg), ?_⟩
  have heq : aeval (glValues g) r = d * aeval (glValues y) f := by
    apply stdEmbInt_injective
    rw [_root_.map_mul, _root_.map_intCast,
      ← aeval_glValues_map_int, ← aeval_glValues_map_int, hr, hy]
  exact isUnit_of_mul_isUnit_right (heq ▸ hu : IsUnit ((d : ℤ_[p.val.val]) * aeval (glValues y) f))

set_option backward.isDefEq.respectTransparency false in
lemma primes_eventually_rat_mem_stdEmbInt (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, algebraMap ℚ ℂ x ∈ Set.range (stdEmbInt p.val) := by
  filter_upwards [primes_eventually_padic_le_one (isAlgebraic_algebraMap x (A := ℚ))]
    with p hp
  specialize hp (algebraMap ℚ _)
  refine ⟨⟨_, hp⟩, ?_⟩
  simp [stdEmbInt_apply]

lemma primes_eventually_lift_GL (a : GL m ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ y, GeneralLinearGroup.map (stdEmbInt p.val) y =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) a := by
  filter_upwards [eventually_all.mpr
    fun i => primes_eventually_rat_mem_stdEmbInt (glEntries a i)] with p hp
  refine exists_GL_map _ (stdEmbInt_injective _) _ fun i => ?_
  rw [glEntries_map]
  exact hp i

lemma Motion.conj (h : Motion G S ρ) (a : GL m ℚ) :
    let F := MulAut.conj (GeneralLinearGroup.map (algebraMap ℚ ℂ) a)
    Motion (G.map F.toMonoidHom) S (F ∘ ρ) := by
  intro F
  apply h.map
  · let Q := C.mapMatrix a.val * mvPolynomialX m m ℚ * C.mapMatrix (a⁻¹).val
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hC (b : GL m ℚ) : (aeval (glValues x)).mapMatrix (C.mapMatrix b.val) =
        (GeneralLinearGroup.map (algebraMap ℚ ℂ) b).val :=
      Matrix.ext fun i j => aeval_C (glValues x) (b.val i j)
    have hQ : (aeval (glValues x)).mapMatrix Q = (F x).val := by
      unfold Q
      rw [_root_.map_mul, _root_.map_mul, hC, hC,
        show (aeval (glValues x)).mapMatrix (mvPolynomialX m m ℚ) = x.val
          from mvPolynomialX_mapMatrix_aeval ℚ x.val, map_inv]
      rfl
    exact congrArg (fun z => z i.1 i.2) hQ
  · rintro f ⟨-, ⟨x, hx, rfl⟩, hf⟩
    exact ⟨x, hx, hf⟩
  · filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
      (primes_eventually_lift_GL a)] with p hp x
    obtain ⟨b, hb⟩ := hp
    exact ⟨b * x * b⁻¹, by rw [_root_.map_mul, _root_.map_mul, map_inv, hb]; rfl⟩

lemma Motion.pow_of_dominant (h : Motion G S ρ) (d : ℕ)
    (hdom : ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S (fun t => ρ t ^ d) := by
  apply h.map (· ^ d) _ hdom
  · exact .of_forall fun _ x => ⟨x ^ d, _root_.map_pow _ _ _⟩
  · let Q := mvPolynomialX m m ℚ ^ d
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hQ : (aeval (glValues x)).mapMatrix Q = (x ^ d).val := by
      unfold Q glValues
      rw [_root_.map_pow, mvPolynomialX_mapMatrix_aeval, Units.val_pow_eq_pow_val]
    exact congrArg (fun z => z i.1 i.2) hQ


/-! ### Residual index and motion -/

theorem exists_modelPoint_pow_specialization
    (s : Set (GL m ℂ)) (f : MvPolynomial (m × m) ℤ) (d : ℕ)
    (hf : ∃ x ∈ s, aeval (glValues (x ^ d)) f ≠ 0) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) →
        ∃ y : GL m (ZMod p.val), IsModelPoint s y ∧ aeval (glValues (y ^ d)) f ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hf
  let z := aeval (glValues (x ^ d)) f
  let R := Algebra.adjoin ℤ (insert z⁻¹ (Set.range (glEntries x)))
  let ι := R.val.toRingHom
  have hi : Function.Injective ι := Subtype.val_injective
  obtain ⟨a, ha⟩ := exists_GL_map ι hi x (fun i =>
    ⟨⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩, rfl⟩)
  have hs : IsModelPoint s a := IsModelPoint.of_map ι hi
    (ha.symm ▸ isModelPoint_of_mem hx)
  have hu : IsUnit (aeval (glValues (a ^ d)) f) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, Algebra.subset_adjoin (Set.mem_insert ..)⟩, hi ?_⟩
    rw [_root_.map_mul, _root_.map_one, ← aeval_glValues_map_int,
      _root_.map_pow, ha]
    exact mul_inv_cancel₀ hfx
  have hfg : R.FG := Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range (glEntries x)).insert z⁻¹, rfl⟩
  have := R.fg_iff_finiteType.mp hfg
  obtain ⟨K, hK, h⟩ := exists_padic_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with p hp σ
  obtain ⟨ψ⟩ := hp σ
  let φ := PadicInt.toZMod.comp ψ
  refine ⟨_, hs.map φ, ?_⟩
  rw [← _root_.map_pow, aeval_glValues_map_int]
  exact (hu.map φ).ne_zero

lemma ResidualBoundedIndex.motion_of_dominant (h : ResidualBoundedIndex G S ρ)
    (hdom : ∀ d : ℕ, d ≠ 0 → ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S ρ := by
  obtain ⟨d, hd⟩ := h
  intro f hf
  obtain ⟨K, hK, h⟩ := exists_modelPoint_pow_specialization G f d.factorial
    (hdom d.factorial (Nat.factorial_ne_zero _) f hf)
  refine ⟨K, hK, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h, hd]
    with p hp hdp σ
  obtain ⟨y, hy, hy'⟩ := hp σ
  obtain ⟨ambient, image, ha, -, hi, hl⟩ := hdp
  have hym : y ^ d.factorial ∈ image := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd
    Subgroup.index_ne_zero_of_finite (ha _ hy)
    (fun m hm hmi => Nat.dvd_factorial hm (hmi.trans hi))).1
  obtain ⟨a, g, hg, hg'⟩ := hl _ hym
  refine ⟨a, g, hg, ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
  rwa [← hg', aeval_glValues_map_int] at hy'

end OAI.NumberTheory.Transcendence.Groups
