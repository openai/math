module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.Fundamental

/-!
# Wild inertia

We use a concrete test for wild inertia, the common kernel on inertia of
all the leading-term characters. On it `g^(p^n)` tends to 1.
Thus modulo the wild group, conjugation by arithmetic Frobenius
is powering by the residue cardinality. We deduce a formula for continuous
additive characters at ℓ≠p, and a finite order bound for abelian characters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-- Common kernel of the tame characters. -/
def wild (p : ℕ) [Fact p.Prime] : Subgroup (GQp p) :=
  (⨅ x, (tameCharacter p x).ker).map (inertia p).subtype

theorem wild_le_inertia : wild p ≤ inertia p := Subgroup.map_subtype_le _

theorem mem_wild {g : inertia p} :
    (g : GQp p) ∈ wild p ↔ ∀ x, tameCharacter p x g = 1 := by
  constructor
  · rintro ⟨h, hm, he⟩
    obtain rfl : h = g := Subtype.ext he
    exact Subgroup.mem_iInf.mp hm
  · exact fun h => ⟨g, Subgroup.mem_iInf.mpr h, rfl⟩

instance : (wild p).Normal where
  conj_mem g hg f := by
    let g' : inertia p := ⟨g, wild_le_inertia hg⟩
    change ((MulAut.conjNormal f g') : GQp p) ∈ _
    rw [mem_wild]
    intro x
    apply Units.ext
    rw [tameCharacter_conj, mem_wild.mp (show (g' : GQp p) ∈ _ from hg)]
    exact smul_one f

theorem isClosed_wild : IsClosed (wild p : Set (GQp p)) := by
  apply (isClosed_inertia p).isClosedEmbedding_subtypeVal.isClosedMap
  rw [Subgroup.coe_iInf]
  refine isClosed_iInter fun x => isOpen_compl_iff.mp ?_
  exact locallyConstant_tameCharacter x {1}ᶜ

theorem wild_pow_lt {g : GQp p} (hg : g ∈ wild p)
    {x : Qpbar p} (hne : g x ≠ x) :
    ‖(g ^ p) x - x‖ < ‖g x - x‖ := by
  let d := Units.mk0 _ (sub_ne_zero.mpr hne)
  have H (n : ℕ) : ∃ y : integers (Qpbar p), residue _ y = n ∧
      (g ^ n) x - x = (y : Qpbar p) * d.val := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      let h : inertia p := ⟨g ^ n, wild_le_inertia (pow_mem hg _)⟩
      have ht := mem_wild.mp (show (h : GQp p) ∈ wild p from pow_mem hg _) d
      refine ⟨y + tameRatio d h, ?_, ?_⟩
      · rw [map_add, hy, ← tameCharacter_coe, ht, Nat.cast_succ, Units.val_one]
      · rw [pow_succ, AlgEquiv.mul_apply, Subring.coe_add, add_mul, ← he,
          tameRatio_coe, div_mul_cancel₀ _ d.ne_zero]
        change _ = _ + (g ^ n) (g x - x)
        rw [map_sub]
        abel
  obtain ⟨y, hy, he⟩ := H p
  rw [he, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr d.ne_zero)
    (residue_eq_zero_iff_norm.mp (hy.trans (CharP.cast_eq_zero _ _)))

theorem tendsto_wild_pow {g : GQp p} (hg : g ∈ wild p) :
    Tendsto (fun n : ℕ => g ^ p ^ n) atTop (𝓝 1) := by
  refine tendsto_krull_iff.mpr fun x hx => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (g ^ p ^ n) x = x := by
    by_contra! hn
    let f : GQp p → ℝ := fun h => ‖h x - x‖
    have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).mpr fun h =>
      (eventually_krull_apply_eq hx h).mono fun i hi => by simp only [f, hi]
    have hlt : StrictAnti (fun n : ℕ => f (g ^ p ^ n)) :=
      strictAnti_nat_of_succ_lt fun n => by
        rw [pow_succ p n, pow_mul]
        exact wild_pow_lt (pow_mem hg _) (hn n)
    exact Set.infinite_range_of_injective hlt.injective
      (hf.range_finite.subset (Set.range_comp_subset_range (fun n : ℕ => g ^ p ^ n) f))
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [show m = n + (m - n) by omega, pow_add, pow_mul]
  generalize p ^ (m - n) = a
  induction a with
  | zero => rw [pow_zero]
  | succ a ih => rw [pow_succ, AlgEquiv.mul_apply, hn, ih]

variable {g : GQp p} {q : ℕ}

theorem IsGeoFrob.inv_conj_wild (hg : IsGeoFrob g q) (u : GQp p) (hu : u ∈ inertia p) :
    g⁻¹ * u * g / u ^ q ∈ wild p := by
  let i : inertia p := ⟨u, hu⟩
  have h : ((MulAut.conjNormal (g⁻¹) i / i ^ q : inertia p) : GQp p) ∈ wild p := by
    rw [mem_wild]
    intro x
    rw [map_div, map_pow, div_eq_one]
    apply Units.ext
    rw [tameCharacter_conj, hg.inv_res, Units.val_pow_eq_pow_val]
  change g⁻¹ * u * (g⁻¹)⁻¹ / u ^ q ∈ _ at h
  rwa [inv_inv] at h

/-- Abelian tame ramification has order dividing q-1. -/
theorem IsGeoFrob.tame_pow {A : Type*} [CommGroup A]
    (hg : IsGeoFrob g q) (hq : 0 < q) (f : GQp p →* A)
    (hw : wild p ≤ f.ker) (u : GQp p) (hu : u ∈ inertia p) :
    f u ^ (q - 1) = 1 := by
  have e := MonoidHom.mem_ker.mp (hw (hg.inv_conj_wild u hu))
  rw [map_div, div_eq_one, map_pow, map_mul, map_mul, map_inv, mul_comm (f g)⁻¹,
    inv_mul_cancel_right] at e
  rw [pow_sub _ (by omega : 1 ≤ q), ← e, pow_one, mul_inv_cancel]

section Additive

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open Multiplicative

theorem additive_eq_one_of_tendsto_pow {G : Type*} [Group G] [TopologicalSpace G]
    (hne : ℓ ≠ p) (f : G →* Multiplicative ℚ_[ℓ]) (hf : Continuous f)
    (x : G) (hx : Tendsto (fun n : ℕ => x ^ p ^ n) atTop (𝓝 1)) :
    f x = 1 := by
  have hc : Continuous fun y => toAdd (f y) := hf
  have H : Tendsto (fun n : ℕ => ‖toAdd (f (x ^ p ^ n))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_one, toAdd_one, norm_zero] using (hc.norm.tendsto 1).comp hx
  have hp1 : ‖(p : ℚ_[ℓ])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hℓ.out hp.out).mpr hne)
  simp only [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow,
    norm_mul, norm_pow, hp1, one_pow, one_mul] at H
  apply toAdd.injective
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds H)

theorem IsGeoFrobAt.tame {K : IntermediateField ℚ ℂ} {ι : qbar →+* Qpbar p}
    (hg : IsGeoFrobAt K ι g) (hne : ℓ ≠ p)
    (f : localInertia K ι → ℚ_[ℓ]) (hf : Continuous f)
    (hmul : ∀ x y, f (x * y) = f x + f y)
    (u v : localInertia K ι) (he : (v : GQp p) = g⁻¹ * u * g) :
    f v = resCard K ι * f u := by
  let φ : localInertia K ι →* Multiplicative ℚ_[ℓ] :=
    MonoidHom.mk' (fun x => ofAdd (f x)) fun x y => by rw [hmul, ofAdd_add]
  have h : φ (v / u ^ resCard K ι) = 1 := by
    apply additive_eq_one_of_tendsto_pow hne _ hf
    apply tendsto_subtype_rng.mpr
    apply tendsto_wild_pow
    rw [Subgroup.coe_div, Subgroup.coe_pow, he]
    exact hg.2.inv_conj_wild _ u.prop.1
  rw [map_div, div_eq_one, map_pow] at h
  exact (congrArg toAdd h).trans ((toAdd_pow ..).trans (nsmul_eq_mul ..))

end Additive

theorem wild_le_ker_of_exponent {A : Type*} [Group A] {N : ℕ}
    (f : GQp p →* A) (hf : IsOpen (f.ker : Set (GQp p)))
    (hexp : ∀ x, f x ^ N = 1) (hN : Nat.Coprime N p) :
    wild p ≤ f.ker := by
  intro x hx
  obtain ⟨n, hn⟩ := ((tendsto_wild_pow hx).eventually (hf.mem_nhds f.ker.one_mem)).exists
  have h : f x ^ p ^ n = 1 := (map_pow ..).symm.trans hn
  exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
    (((hN.of_dvd_left (orderOf_dvd_of_pow_eq_one (hexp x))).pow_right n).eq_one_of_dvd
      (orderOf_dvd_of_pow_eq_one h)))

end OAI.NumberTheory.Transcendence.Arith.Local
