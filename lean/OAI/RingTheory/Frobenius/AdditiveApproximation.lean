module

public import OAI.RingTheory.Frobenius.Confinement
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extraction and additive confinement

For a sum of additive polynomials, use a common p-basis to produce bounded
coordinate extractors for the principal part. Confinement for the resulting
recurrence then gives approximation coordinatewise.

More precisely, write `P(z) = Σᵢ Σⱼ aᵢⱼ zᵢ^{p^j}` with principal part
`y = Σᵢ aᵢ zᵢ^{qᵢ}` anisotropic over the residue field of `K`, and assume
`P(z) ∈ K + O` with O the unit ball of `M`. First we construct extractors
`Eᵢ` computing `zᵢ` from `y`: request the extraction identity on K
and interpolate; it then holds on M by the common p-basis.

This turns the assumption into

`y + Σᵢ Σⱼ Gᵢⱼ(y) ∈ K + O`,

where the terms G come from non-principal degrees, so have
sublinear growth. Thus we get an update rule improving every approximation
with error > 1. Now confinement gives `y ∈ K + O`, and applying E gives
each `zᵢ ∈ K + O`.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean Reduction

noncomputable section

universe u v

variable {M : Type u} [NormedField M] {K : Subfield M}
  {σ : Type*} [Finite σ]

/-- An orthonormal p-basis of the ambient field that restricts to a p-basis of `K`. -/
structure CommonPBasis (p : ℕ) (K : Subfield M) (x : σ → M) :
    Prop extends IsOrthonormalPBasis p x where
  mem : ∀ j, x j ∈ K
  subfieldBasis : IsPBasis p (fun j => (⟨x j, mem j⟩ : K))

variable {p : ℕ} {x : σ → M}

theorem CommonPBasis.coeff_mem (hx : CommonPBasis p K x) {z} (hz : z ∈ K) (e) :
    hx.pBasis.coeff z e ∈ K := by
  rw [show hx.pBasis.coeff z e = _ from (hx.subfieldBasis.map_coeff K.subtype hx.pBasis ⟨z,
    hz⟩ e).symm]
  exact Subtype.property _

variable [IsUltrametricDist M]

theorem CommonPBasis.pow [Fact p.Prime] [CharP M p] (hx : CommonPBasis p K x) (n : ℕ) :
    CommonPBasis (p ^ n) K x :=
  ⟨hx.toIsOrthonormalPBasis.pow n, hx.mem, hx.subfieldBasis.pow n⟩

section Interpolate

variable {r q Q : ℕ}

/-- A bounded additive map preserving `K` and intertwining scaling by `Q`-th and `r`-th powers. -/
private structure Extractor (K : Subfield M) (Q r q : ℕ) (E : M →+ M) : Prop where
  scale : ∀ t y, E (t ^ Q * y) = t ^ r * E y
  mapsTo : Set.MapsTo E K K
  bound : ∀ y, ‖E y‖ ^ q ≤ ‖y‖

private lemma add_bound {b : ℝ} {y z : M} (hy : ‖y‖ ^ q ≤ b) (hz : ‖z‖ ^ q ≤ b) :
    ‖y + z‖ ^ q ≤ b := by
  rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max y z) with h | h
  · exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans hy
  · exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans hz

variable [NeZero Q] [NeZero q] [NeZero r] [IsFrobeniusExponent M Q] [IsFrobeniusExponent M r]

/-- Interpolate a bounded graph over `K` by a bounded Frobenius-semilinear
extractor on `M`. Use Gaussian elimination with maximal pivots; this avoids
any completeness assumption. -/
private lemma interpolate (hx : CommonPBasis Q K x) (hr : r * q = Q)
    (R : M → M → Prop)
    (hb : ∀ y z, R y z → y ∈ K ∧ z ∈ K ∧ ‖z‖ ^ q ≤ ‖y‖)
    (hs : ∀ y z, R y z → ∀ y' z', R y' z' → ∀ t ∈ K,
      R (y - t ^ Q * y') (z - t ^ r * z')) :
    ∃ E : M →+ M, Extractor K Q r q E ∧ ∀ y z, R y z → E y = z := by
  classical
  have := Fintype.ofFinite (σ → Fin Q)
  let C := hx.pBasis.coeff
  let supp (s : Finset (σ → Fin Q)) (y : M) := ∀ e ∉ s, C y e = 0
  suffices ∀ s, ∃ E : M →+ M, Extractor K Q r q E ∧ ∀ y z, R y z → supp s y → E y = z by
    obtain ⟨E, he, h⟩ := this Finset.univ
    exact ⟨E, he, fun y z hR => h y z hR (by simp [supp])⟩
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases trivialCase : ∀ y z, R y z → supp s y → z = 0
  · exact ⟨0, ⟨by simp, fun _ _ => K.zero_mem, by simp [NeZero.ne]⟩,
      fun y z h h' => (trivialCase y z h h').symm⟩
  push Not at trivialCase
  obtain ⟨b, a, Rba, sb, ha⟩ := trivialCase
  obtain ⟨bK, aK, hab⟩ := hb _ _ Rba
  obtain ⟨e, he⟩ := Finite.exists_max fun e => ‖C b e‖ ^ Q
  have piv : ‖b‖ ≤ ‖C b e‖ ^ Q := by
    calc
      _ = ‖pSum Q x (C b)‖ := by rw [hx.pBasis.pSum_coeff]
      _ ≤ _ := norm_pSum_le (fun i => (hx.unit i).le) (by positivity) he
  have nz : C b e ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (NeZero.ne Q)] at piv
    exact (pow_pos (norm_pos_iff.mpr ha) q).not_ge (hab.trans piv)
  obtain ⟨E, he, ih⟩ := ih (s.erase e)
    (Finset.erase_ssubset (by_contradiction fun h => nz (sb e h)))
  -- Want to additionally hit a on b. Subtract a multiple of (b,a) from
  -- any constraint on y supported on s; the resulting constraint misses e,
  -- so already handled by E.
  let t y := C y e / C b e
  have tK y (h : y ∈ K) : t y ∈ K := div_mem (hx.coeff_mem h e) (hx.coeff_mem bK e)
  let E' : M →+ M := {
    toFun := fun y => E y + t y ^ r * (a - E b)
    map_zero' := by simp [t, C, NeZero.ne]
    map_add' := by
      intro y z
      have h : t (y + z) = t y + t z := by simp [t, C, hx.pBasis.coeff_add, add_div]
      rw [map_add, h, IsFrobeniusExponent.add_pow, add_mul, add_add_add_comm]
  }
  refine ⟨E', ⟨?_, fun y h => add_mem (he.mapsTo h)
    (mul_mem (pow_mem (tK y h) _) (sub_mem aK (he.mapsTo bK))), ?_⟩, ?_⟩
  · intro c y
    have h : t (c ^ Q * y) = c * t y := by simp [t, C, hx.pBasis.coeff_pow_mul, mul_div_assoc]
    simp [E', he.scale, h, mul_pow, mul_add, mul_assoc]
  · intro y
    apply add_bound (he.bound y)
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, hr]
    have hd : ‖a - E b‖ ^ q ≤ ‖b‖ := by
      rw [sub_eq_add_neg]
      exact add_bound hab (by rw [norm_neg]; exact he.bound b)
    calc
      _ ≤ ‖t y‖ ^ Q * ‖C b e‖ ^ Q := by gcongr; exact hd.trans piv
      _ = ‖C y e‖ ^ Q := by rw [← mul_pow, ← norm_mul, div_mul_cancel₀ _ nz]
      _ ≤ _ := hx.toIsOrthonormalPBasis.coeff_bound y e
  · intro y z hy sy
    have g := ih _ _ (hs _ _ hy _ _ Rba (t y) (tK _ (hb _ _ hy).1)) (by
      intro i hi
      unfold C
      rw [hx.pBasis.coeff_sub, hx.pBasis.coeff_pow_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change C y i - t y * C b i = 0
      by_cases hie : i = e
      · rw [hie, div_mul_cancel₀ _ nz, sub_self]
      · have hout : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hie, h⟩)
        rw [sy i hout, sb i hout, mul_zero, sub_self])
    rw [map_sub, he.scale, sub_eq_sub_iff_add_eq_add] at g
    change E y + _ = z
    rw [mul_sub, ← add_sub_assoc, g, add_sub_cancel_right]

end Interpolate

variable {ι : Type v} [Fintype ι]

/-- Reduction-anisotropy gives a sharp estimate by scaling to unit weight. -/
private lemma coercive [AllRadii M] {Q : ℕ} [NeZero Q]
    (q r : ι → ℕ) (hr : ∀ i, r i * q i = Q)
    (a : ι → M) (ha : ∀ i, ‖a i‖ ≤ 1)
    (han : ∀ v : ι → ResidueRing M, ∑ j, residue (a j) * v j ^ q j = 0 → v = 0)
    (z : ι → M) (i) : ‖z i‖ ^ q i ≤ ‖∑ j, a j * z j ^ q j‖ := by
  let : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => ‖z j‖ ^ q j
  refine (hk i).trans ?_
  by_cases h : ‖z k‖ ^ q k ≤ 0
  · exact h.trans (norm_nonneg _)
  replace h := (not_le.mp h)
  obtain ⟨t, ht⟩ := AllRadii.exists_norm_eq (R := M)
    ((‖z k‖ ^ q k) ^ ((Q : ℝ)⁻¹)) (Real.rpow_pos_of_pos h _)
  have he : ‖t‖ ^ Q = ‖z k‖ ^ q k := by
    rw [ht, Real.rpow_inv_natCast_pow h.le (NeZero.ne Q)]
  let v j := z j / t ^ r j
  have eq j : v j ^ q j = z j ^ q j / t ^ Q := by rw [div_pow, ← pow_mul, hr]
  have nv j : ‖v j ^ q j‖ ≤ 1 := by
    rw [eq, norm_div, norm_pow, norm_pow, he]
    exact (div_le_one h).mpr (hk j)
  have v0 j : ‖v j‖ ≤ 1 := by
    have hq := right_ne_zero_of_mul ((hr j).trans_ne (NeZero.ne Q))
    by_contra! h
    exact (one_lt_pow₀ h hq).not_ge (by rw [← norm_pow]; exact nv j)
  have unit : ‖∑ j, a j * v j ^ q j‖ = 1 := by
    apply residue_ne_zero.mp
    rw [residue_sum (fun j _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (nv j))]
    simp only [fun j => residue_mul (ha j) (nv j), fun j => residue_pow (v0 j)]
    intro hz
    have van : residue (v k) = 0 := congrFun (han _ hz) k
    have nz : residue (v k ^ q k) ≠ 0 := residue_ne_zero.mpr (by
      rw [eq, norm_div, norm_pow, norm_pow, he, div_self h.ne'])
    apply nz
    rw [residue_pow (v0 k), van, zero_pow]
    exact right_ne_zero_of_mul ((hr k).trans_ne (NeZero.ne Q))
  simp only [eq, div_eq_mul_inv, ← mul_assoc] at unit
  rw [← Finset.sum_mul, ← div_eq_mul_inv, norm_div, norm_pow, he,
    div_eq_one_iff_eq h.ne'] at unit
  exact unit.ge

variable [Fact p.Prime] [CharP M p] [AllRadii K]

private lemma extract (hx : CommonPBasis p K x)
    (d e : ι → ℕ) (n : ℕ) (hr : ∀ i, p ^ e i * p ^ d i = p ^ n)
    (a : ι → K) (ha : ∀ i, ‖a i‖ ≤ 1)
    (han : ∀ v : ι → ResidueRing K, ∑ j, residue (a j) * v j ^ (p ^ d j) = 0 → v = 0)
    (i : ι) :
    ∃ E : M →+ M, Extractor K (p ^ n) (p ^ e i) (p ^ d i) E ∧
      ∀ z : ι → M, E (∑ j, (a j : M) * z j ^ (p ^ d j)) = z i := by
  classical
  let R (y w) := ∃ z : ι → M, (∀ j, z j ∈ K) ∧
    y = ∑ j, (a j : M) * z j ^ (p ^ d j) ∧ w = z i
  obtain ⟨E, he, key⟩ := interpolate (hx.pow n) (hr i) R (by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    refine ⟨sum_mem (fun j _ => mul_mem (a j).property (pow_mem (hz j) _)), hz i, ?_⟩
    simpa [← K.norm_coe] using coercive _ _ hr a ha han (fun j => ⟨z j, hz j⟩) i)
    (by
      rintro _ _ ⟨z, hz, rfl, rfl⟩ _ _ ⟨z', hz', rfl, rfl⟩ t ht
      refine ⟨fun j => z j - t ^ (p ^ e j) * z' j,
        fun j => sub_mem (hz j) (mul_mem (pow_mem ht _) (hz' j)), ?_, rfl⟩
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_pow_char_pow, mul_sub, mul_pow, ← pow_mul, hr, mul_left_comm (t ^ _)])
  -- The extractor on K extends to M: use the common p-basis.
  have single j (z : M) (hz : z ∈ K) :
      E ((a j : M) * z ^ (p ^ d j)) = if i = j then z else 0 := by
    apply key
    refine ⟨fun k => if k = j then z else 0, fun k => by dsimp; split; exact hz; exact K.zero_mem,
      ?_, rfl⟩
    simp [apply_ite, NeZero.ne]
  have all j (z : M) : E ((a j : M) * z ^ (p ^ d j)) = if i = j then z else 0 := by
    obtain ⟨c, rfl⟩ := (hx.pow (e j)).pBasis.spanning z
    have := Fintype.ofFinite (σ → Fin (p ^ e j))
    rw [pSum_eq, sum_pow_char_pow, Finset.mul_sum, map_sum]
    simp_rw [mul_pow, ← pow_mul, hr,
      mul_left_comm ((a j : M)) (_ ^ (p ^ n)), he.scale, single j _ (pMonomial_mem_subfield hx.mem _)]
    split
    · subst j; rfl
    · simp
  exact ⟨E, he, fun z => by simp [all]⟩

/-- Approximation descends through any additive polynomial system
with anisotropic principal part over the residue field of `K`. -/
theorem CommonPBasis.approx_of_additive (hx : CommonPBasis p K x) (h : Confined.{u, v} p K)
    (d : ι → ℕ) (a : ι → ℕ → UnitBall K)
    (han : ∀ v : ι → ResidueRing K,
      ∑ i, ResidueRing.mk (a i (d i)) * v i ^ (p ^ d i) = 0 → v = 0)
    (z : ι → M)
    (hz : ∃ b ∈ K, ‖(∑ i, ∑ j ∈ Finset.range (d i + 1),
      K.subtype (a i j) * z i ^ (p ^ j)) - b‖ ≤ 1) :
    ∀ i, ∃ b ∈ K, ‖z i - b‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := (Set.finite_range d).bddAbove
  let e i := n - d i
  have hr i : p ^ e i * p ^ d i = p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (hn (Set.mem_range_self i))]
  choose E he key using extract hx d e n hr (fun i => a i (d i))
    (fun i => (a i (d i)).norm_le_one) (by simp only [residue_coe]; exact han)
  let y := ∑ i, K.subtype (a i (d i)) * z i ^ (p ^ d i)
  have hy i : E i y = z i := key i z
  let G (k : Σ i, Fin (d i)) : M →+ M := {
    toFun := fun w => K.subtype (a k.1 k.2) * E k.1 w ^ (p ^ k.2.val)
    map_zero' := by simp [NeZero.ne]
    map_add' := by intros; rw [map_add, add_pow_char_pow, mul_add]
  }
  obtain ⟨b, hb, hz⟩ := hz
  have hyb : ‖(∑ k, G k y) + y - b‖ ≤ 1 := by
    rw [Fintype.sum_sigma]
    simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range] at hz
    exact hz
  have lt (i) (j : Fin (d i)) : p ^ j.val < p ^ d i :=
    pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt j.isLt
  have approx : ∃ v ∈ K, ‖y - v‖ ≤ 1 := by
    refine h (n := n) (fun k => p ^ e k.1 * p ^ k.2.val) G ?_ ?_ ?_ hb y ?_
    · intro k
      exact (Nat.mul_lt_mul_of_pos_left (lt _ _) (NeZero.pos _)).trans_eq (hr _)
    · intro k t w
      simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [(he k.1).scale, mul_pow, ← pow_mul, mul_left_comm]
    · intro k w hw
      exact mul_mem (a k.1 k.2).val.property (pow_mem ((he k.1).mapsTo hw) _)
    · intro w _ hw
      rw [show y - (b - ∑ k, G k w) = (∑ k, G k y) + y - b - ∑ k, G k (y - w) by
        simp_rw [map_sub, Finset.sum_sub_distrib]; abel]
      refine Ultrametric.sub_lt (hyb.trans_lt hw) (Ultrametric.sum_lt (zero_lt_one.trans hw) ?_)
      rintro ⟨i, j⟩ -
      simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) (show ‖K.subtype (a i j)‖ ≤ 1
        from (a i j).norm_le_one)).trans_lt ?_
      rcases le_or_gt ‖E i (y - w)‖ 1 with hu | hu
      · exact (pow_le_one₀ (norm_nonneg _) hu).trans_lt hw
      · exact (pow_lt_pow_right₀ hu (lt i j)).trans_le ((he i).bound _)
  obtain ⟨v, hK, hv⟩ := approx
  intro i
  refine ⟨E i v, (he i).mapsTo hK, ?_⟩
  rw [← hy, ← map_sub]
  by_contra! h'
  exact (((he i).bound _).trans hv).not_gt (one_lt_pow₀ h' (NeZero.ne _))

end

end OAI.RingTheory.Frobenius
