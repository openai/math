module

public import OAI.NumberTheory.Langlands.KummerSystem.Kummer
public import OAI.NumberTheory.Langlands.LocalWD.Away.Detect
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.Uniformizer
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Tameness via leading coefficients

If `g` belongs to inertia and fixes a tower of p-power roots of
an element of nonzero valuation, then `g` is invisible to mod-p
characters (even on open subgroups), provided the residue characteristic
differs from `p`.

Indeed for any element `y ≠ 0`, the reduction of `g(y)/y` depends
only on valuation by the inertia condition. Raising to a power prime
to p we may match the valuation with that of an element in the tower
of roots (hence fixed). Consequently if `g^p(y)=y`, this reduction
is trivial. Now if `g^p(x)=x` take `y = g(x) - x`: by telescoping the
sum of conjugates vanishes, impossible for nonzero y. Thus g and g^p
have the same fixed field.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

private theorem rel (x y : K) (hx : ‖x‖ < 1) (hx₀ : x ≠ 0) (hy : y ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ m : ℤ, ‖y‖ ^ n = ‖x‖ ^ m := by
  have hz : 0 < ordInt x := by
    have h : (0 : WithTop ℤ) < (ordInt x : WithTop ℤ) := by
      rw [coe_ordInt hx₀]; exact ord_pos.mpr hx
    exact WithTop.coe_lt_coe.mp h
  refine ⟨(ordInt x).toNat, by omega, ordInt y, ?_⟩
  rw [(isUnif_uniformizer K).norm_eq_zpow hy, (isUnif_uniformizer K).norm_eq_zpow hx₀,
      ← zpow_natCast, Int.toNat_of_nonneg hz.le]
  rw [← zpow_mul, ← zpow_mul, mul_comm]

open IntermediateField in
private theorem rel_alg (x : K) (y : AlgClosure K) (hx : ‖x‖ < 1)
    (hx₀ : x ≠ 0) (hy : y ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ m : ℤ, ‖y‖ ^ n = ‖x‖ ^ m := by
  let E := K⟮y⟯
  let : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let y' : E := ⟨y, mem_adjoin_simple_self K y⟩
  have h := rel (algebraMap K E x) y' (by rwa [norm_algebraMap''])
    ((map_ne_zero _).mpr hx₀) (fun h => hy (congrArg Subtype.val h))
  rw [norm_algebraMap''] at h
  exact h

private def ratio (g : AbsGal K) (y : AlgClosure K) : integers (AlgClosure K) :=
  ⟨g y / y, by
    change ‖_‖ ≤ 1
    rw [norm_div, norm_gal_apply]
    exact div_self_le_one _⟩

private theorem res_gal (g : AbsGal K) (hi : g ∈ AbsGal.inertia K) (y) :
    residue _ (integers.gal K (AlgClosure K) g y) = residue _ y := by
  rw [← residueGal_residue, residueGal_eq_frob, (AbsGal.mem_inertia _ _).mp hi, map_one]
  rfl

private theorem ratio_fixed (g : AbsGal K) (y) (hy : y ≠ 0) (h : g y = y) :
    ratio g y = 1 :=
  Subtype.ext (show g y / y = 1 by rw [h, div_self hy])

private theorem res_pow (g : AbsGal K) (hi : g ∈ AbsGal.inertia K)
    (y) (hy : y ≠ 0) (n : ℕ) :
    residue _ (ratio (g ^ n) y) = residue _ (ratio g y) ^ n := by
  induction n with
  | zero => rw [pow_zero, ratio_fixed _ _ hy rfl, map_one, pow_zero]
  | succ n ih =>
    have h : ratio (g ^ (n+1)) y =
        integers.gal K (AlgClosure K) g (ratio (g ^ n) y) * ratio g y := by
      apply Subtype.ext
      rw [pow_succ', Subring.coe_mul, integers.coe_gal]
      change g ((g ^ n) y) / y = g ((g ^ n) y / y) * (g y / y)
      rw [map_div₀, div_mul_div_cancel₀ ((map_ne_zero g).mpr hy)]
    rw [h, map_mul, res_gal _ hi, ih, pow_succ]

private theorem res_match (g : AbsGal K) (hi : g ∈ AbsGal.inertia K)
    (y) (hy : y ≠ 0) (d : ℕ) (z) (hz : g z = z) (h : ‖y‖ ^ d = ‖z‖) :
    residue _ (ratio g y) ^ d = 1 := by
  have hnorm : ‖y ^ d / z‖ = 1 := by
    rw [norm_div, norm_pow, ← h, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]
  let u : integers (AlgClosure K) := ⟨y ^ d / z, hnorm.le⟩
  have hru : residue _ u ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, integers.mem_maximalIdeal]
    exact not_lt.mpr hnorm.ge
  have he : integers.gal K (AlgClosure K) g u = ratio g y ^ d * u := by
    apply Subtype.ext
    rw [integers.coe_gal]
    change g (y ^ d / z) = (g y / y) ^ d * (y ^ d / z)
    rw [map_div₀, hz, map_pow, div_pow, div_mul_div_cancel₀ (pow_ne_zero d hy)]
  have hr := res_gal g hi u
  rw [he, map_mul, map_pow] at hr
  exact mul_right_cancel₀ hru (hr.trans (one_mul _).symm)

variable (s : KummerSystem K p) (hx : ‖s.x‖ < 1)
    (g : AbsGal K) (hi : g ∈ AbsGal.inertia K) (hc : s.c g = 0)

include hx hi hc

private theorem res_one (y) (hy : y ≠ 0) (hf : (g ^ p) y = y) : residue _ (ratio g y) = 1 := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨n, hn, m, hm⟩ := rel_alg s.x y hx s.ne_zero hy
  obtain ⟨j, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have h₁ : residue _ (ratio g y) ^ p = 1 := by
    rw [← res_pow _ hi _ hy, ratio_fixed _ _ hy hf, map_one]
  have h₂ : residue _ (ratio g y) ^ d = 1 := by
    apply res_match _ hi _ hy d (s.u j ^ m)
    · rw [map_zpow₀, s.spec, hc, s.ζ_zero, one_mul]
    · apply (pow_left_inj₀ (by positivity) (norm_nonneg _) (pow_ne_zero j hp.ne_zero)).mp
      rw [← pow_mul, mul_comm d, hm, ← norm_pow,
        ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, s.pow_u,
        norm_zpow, norm_algebraMap'']
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  rwa [(hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one, orderOf_dvd_iff_pow_eq_one, pow_one] at h

variable (hne : (resChar K).val ≠ p)
include hne

private theorem fixed (x) (hf : (g ^ p) x = x) : g x = x := by
  by_contra hn
  let y := g x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hn
  have hyf : (g ^ p) y = y := by
    have h : (g ^ p) (g x) = g x := by
      change (g ^ p * g) x = _
      rw [← pow_succ, pow_succ']
      change g ((g ^ p) x) = _
      rw [hf]
    dsimp only [y]
    rw [map_sub, h, hf]
  have hsum : ∑ i ∈ Finset.range p, ratio (g ^ i) y = 0 := by
    apply Subtype.ext
    change (integers _).subtype _ = _
    rw [map_sum]
    change ∑ i ∈ Finset.range p, (g ^ i) (g x - x) / y = 0
    have h (i : ℕ) : (g ^ i) (g x - x) = (g ^ (i+1)) x - (g ^ i) x := by
      rw [map_sub, pow_succ]; rfl
    simp only [div_eq_mul_inv, ← Finset.sum_mul, h]
    rw [Finset.sum_range_sub (fun i => (g ^ i) x), hf, pow_zero, AlgEquiv.one_apply, sub_self,
      zero_mul]
  have hcast : (p : resField (AlgClosure K)) = 0 := by
    simpa only [map_sum, res_pow _ hi _ hy, res_one s hx g hi hc y hy hyf, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_one, map_zero]
      using congrArg (residue _) hsum
  have hbase : (p : resField K) = 0 := by
    apply (algebraMap _ (resField (AlgClosure K))).injective
    rw [map_natCast, map_zero, hcast]
  exact hne ((Nat.prime_dvd_prime_iff_eq (resChar K).prop Fact.out).mp
    ((CharP.cast_eq_zero_iff _ _ _).mp hbase))

open IntermediateField in
public theorem invisible : Invisible p g := by
  intro H ho hg f hf hf'
  let F : H →* Multiplicative (ZMod p) := MonoidHom.mk' (Multiplicative.ofAdd ∘ f) hf
  have hk := F.ker.isOpen_of_mem_nhds hf'
  have hk' : IsOpen (F.ker.map H.subtype : Set (AbsGal K)) :=
    ho.isOpenMap_subtype_val _ hk
  let J : ClosedSubgroup (AbsGal K) :=
    ⟨_, (F.ker.map H.subtype).isClosed_of_isOpen hk'⟩
  let t : H := ⟨g, hg⟩
  have hp : g ^ p ∈ J.toSubgroup := by
    refine ⟨t ^ p, ?_, rfl⟩
    change F (t ^ p) = 1
    rw [map_pow]
    change p • f t = 0
    simp [nsmul_eq_mul]
  have hg' : g ∈ J.toSubgroup := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField J, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x h => fixed s hx g hi hc hne x ((mem_fixedField_iff _ _).mp h _ hp)
  obtain ⟨t', ht', he⟩ := hg'
  change t ∈ F.ker
  exact (show t' = t from Subtype.ext he) ▸ ht'

end OAI.NumberTheory.Langlands.LocalWD.Away
