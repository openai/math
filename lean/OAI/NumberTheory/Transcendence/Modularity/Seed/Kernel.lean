module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Wild
import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# WD calculation: tameness, trace separation and regularity

For determinant-1 inertia in two dimensions over ℤp, an inertial element
of nonzero discriminant stays nonscalar mod p. Also inertia traces form
a finite set depending only on p. We give direct proofs from
`Arith.Local.Wild` and the Frobenius relation.

We also fix a generator mod wild and study the quadratic character in
the scalar-type case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Matrix Filter Topology
open Nat (Primes)

variable {p q : Primes}

/-! ### Choosing a tame generator -/

private lemma tameCompact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : (Qpbar q)ˣ → Set X) (hS : ∀ a, IsClosed (S a))
    (hne : ∀ a, (S a).Nonempty)
    (hmono : ∀ a b n, tameCharacter q b = tameCharacter q a ^ (n : ℤ) → S a ⊆ S b) :
    ∃ x, ∀ a, x ∈ S a := by
  have hd : Directed (· ⊇ ·) S := by
    intro a b
    obtain ⟨F, fd, ha, hb⟩ := ((largeCoeff_fd q).and ((largeCoeff_mem a.val).and
      (largeCoeff_mem b.val))).exists
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integers F)
    let u : (Qpbar q)ˣ := Units.mk0 (π : F) (fun h ↦ hπ.ne_zero (Subtype.ext (Subtype.ext h)))
    suffices aux : ∀ x : (Qpbar q)ˣ, x.val ∈ F → S u ⊆ S x from ⟨u, aux a ha, aux b hb⟩
    intro x hx
    obtain ⟨n, hn⟩ := exists_norm_zpow (x := (⟨_, hx⟩ : F)) hπ
      (fun h ↦ x.ne_zero (congrArg Subtype.val h))
    refine hmono _ _ n ?_
    refine Eq.trans ?_ (map_zpow (tameCharacter q) u n)
    exact tameCharacter_eq (by rw [Units.val_zpow_eq_zpow_val, norm_zpow]; exact hn)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hd hne
    (fun a ↦ (hS a).isCompact) hS
  exact ⟨x, Set.mem_iInter.mp hx⟩

/-- A tame generator in any closed inertia subgroup. -/
theorem exists_tame_generator
    (H : Subgroup (GQp q)) (hc : IsClosed (H : Set (GQp q))) (hi : H ≤ inertia q) :
    ∃ t : H, ∀ g : H, ∃ y ∈ closure (Set.range (fun n : ℕ ↦ t ^ n)),
      g.val / y.val ∈ wild q := by
  let i : H →* inertia q := Subgroup.inclusion hi
  let c (a : (Qpbar q)ˣ) := (tameCharacter q a).comp i
  have lc a : IsLocallyConstant (c a) :=
    (locallyConstant_tameCharacter a).comp_continuous
      (continuous_subtype_val.subtype_mk _)
  have funpow a b (n : ℤ) (h : tameCharacter q b = tameCharacter q a ^ n) (g : H) :
      c b g = c a g ^ n :=
    (DFunLike.congr_fun h (i g)).trans (MonoidHom.zpow_apply ..)
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨t, ht⟩ : ∃ t : H, ∀ a (g : H), ∃ n : ℕ, c a (t ^ n) = c a g := by
    refine tameCompact (fun a ↦ {t | ∀ g : H, ∃ n : ℕ, c a (t ^ n) = c a g}) ?_ ?_ ?_
    · intro a
      simp_rw [map_pow]
      exact isOpen_compl_iff.mp
        (lc a {z | ∀ g : H, ∃ n : ℕ, z ^ n = c a g}ᶜ)
    · intro a
      have : Finite (c a).range := (lc a).range_finite
      obtain ⟨x, hx⟩ := IsCyclic.exists_monoid_generator (α := (c a).range)
      obtain ⟨y, hy⟩ := x.prop
      refine ⟨y, fun g ↦ ?_⟩
      obtain ⟨n, hn⟩ := hx ⟨_, g, rfl⟩
      refine ⟨n, ?_⟩
      rw [map_pow, hy]
      exact congrArg Subtype.val hn
    · intro a b n h y hy g
      obtain ⟨m, hm⟩ := hy g
      exact ⟨m, by rw [funpow a b n h, funpow a b n h, hm]⟩
  refine ⟨t, fun g ↦ ?_⟩
  let K := closure (Set.range (fun n : ℕ ↦ t ^ n))
  obtain ⟨y, hy⟩ : ∃ y, ∀ a, y ∈ K ∧ c a y = c a g := by
    refine tameCompact (fun a ↦ K ∩ {y | c a y = c a g}) ?_ ?_ ?_
    · exact fun a ↦ isClosed_closure.inter (isOpen_compl_iff.mp (lc a {c a g}ᶜ))
    · intro a
      obtain ⟨n, hn⟩ := ht a g
      exact ⟨_, subset_closure ⟨n, rfl⟩, hn⟩
    · rintro a b n h y ⟨h1, h2 : c a y = _⟩
      exact ⟨h1, show c b y = _ by rw [funpow a b n h, funpow a b n h, h2]⟩
  exact ⟨y, (hy 1).1, (mem_wild (g := i g / i y)).mpr fun a ↦
    (map_div ..).trans (div_eq_one.mpr (hy a).2.symm)⟩

/-- A tame generator. -/
def tau (q : Primes) : GQp q :=
  (exists_tame_generator (inertia q) (isClosed_inertia _) le_rfl).choose.val

lemma tau_mem (q : Primes) : tau q ∈ inertia q :=
  (exists_tame_generator _ (isClosed_inertia _) le_rfl).choose.prop

lemma tau_wild {g : GQp q} (hg : g ∈ inertia q) :
    ∃ y ∈ closure (Set.range (fun n : ℕ ↦ tau q ^ n)), g / y ∈ wild q := by
  obtain ⟨y, hy, hw⟩ :=
    (exists_tame_generator _ (isClosed_inertia _) le_rfl).choose_spec ⟨g, hg⟩
  exact ⟨y.val, closure_minimal (by rintro _ ⟨n,rfl⟩; exact subset_closure ⟨n,rfl⟩)
    (isClosed_closure.preimage continuous_subtype_val) hy, hw⟩

lemma inertia_comm_wild {g h : GQp q} (hg : g ∈ inertia q) (hh : h ∈ inertia q) :
    g*h / (h*g) ∈ wild q := by
  let x : inertia q := ⟨_, hg⟩
  let y : inertia q := ⟨_, hh⟩
  exact (mem_wild (g := x*y / (y*x))).mpr fun a ↦ by
    rw [map_div, map_mul, map_mul, div_eq_one]; exact mul_comm ..

/-! ### Wild kernel -/

abbrev M₂ (A : Type*) := Matrix (Fin 2) (Fin 2) A

theorem wild_kernel_bar (ne : q ≠ p) {r : GR (GQp q) (OBar p)}
    (hc : Continuous r) {g : GQp q} (hg : g ∈ wild q)
    (h : r.reduceBar g = 1) :
    r g = 1 := by
  let x (y : GQp q) := (r y).val - 1
  apply Units.ext
  refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
  by_contra hne
  have ht : 0 < ‖x g i j‖ := norm_pos_iff.mpr hne
  have hx : Continuous x := (Units.continuous_val.comp hc).sub continuous_const
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ k, ‖x (g ^ q.val ^ n) i k‖ < ‖x g i j‖ := by
    apply Filter.Eventually.exists (f := atTop)
    refine eventually_all.mpr fun k ↦ ?_
    exact (((hx.matrix_elem i k).norm.tendsto _).comp (tendsto_wild_pow hg)).eventually
      (gt_mem_nhds (by simpa [x] using ht))
  let π := IsLocalRing.residue (OBar p)
  have hπ : π.mapMatrix (r g).val = 1 := congrArg Units.val h
  have hq : ¬p.val ∣ q.val := p.2.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes p.2 q.2).mpr fun e ↦ ne (Subtype.ext e.symm))
  have hu : IsUnit (∑ i ∈ Finset.range (q.val ^ n), (r g).val ^ i) := by
    rw [isUnit_iff_isUnit_det]
    apply IsUnit.of_map π
    rw [π.map_det, ← isUnit_iff_isUnit_det]
    simp only [map_sum, _root_.map_pow, hπ, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have qn := ((Arith.Local.isUnit_natCast p (Qpbar p) q).mpr hq).pow n
    simpa using (qn.map π).map (algebraMap _ (M₂ (kBar p)))
  let y := x (g ^ q.val ^ n)
  have eq : x g * hu.unit.val = y := by
    simpa only [y, x, IsUnit.unit_spec, _root_.map_pow, Units.val_pow_eq_pow_val] using
      mul_geom_sum (r g).val (q.val ^ n)
  have e : y * (hu.unit⁻¹).val = x g := by rw [← eq, mul_assoc, Units.mul_inv, mul_one]
  have hlt (k) : ‖y i k * (hu.unit⁻¹).val k j‖ < ‖x g i j‖ :=
    (norm_mul_le ..).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)).trans_lt (hn k))
  apply lt_irrefl ‖x g i j‖
  nth_rw 1 [← e]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hlt _) (hlt _))

section
variable {G : Type*} [Monoid G]

abbrev red (r : GR G ℤ_[p]) := r.map PadicInt.toZMod
abbrev up (r : GR G ℤ_[p]) := r.map (algebraMap _ (OBar p))

lemma up_red (r : GR G ℤ_[p]) :
    (up r).reduceBar = (red r).map (algebraMap _ (kBar p)) :=
  GR.ext fun _ _ _ ↦ residue_algebraMap_zp p (Qpbar p) _

end

lemma gl_inj {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) :
    Function.Injective (GeneralLinearGroup.map (n := Fin 2) f) := by
  intro x y e
  exact Units.ext (Matrix.ext fun i j ↦ hf
    (congrArg (fun z : GL (Fin 2) B ↦ z i j) e))

lemma wild_kernel (ne : q ≠ p) {r : GR (GQp q) ℤ_[p]} (hc : Continuous r)
    {g : GQp q} (hg : g ∈ wild q) (h : red r g = 1) : r g = 1 := by
  apply gl_inj (FaithfulSMul.algebraMap_injective _ (OBar p))
  rw [_root_.map_one]
  refine wild_kernel_bar ne (r := up r) (GR.continuous_map hc (continuous_algebraMap ..)) hg ?_
  rw [up_red, GR.map_apply, h, _root_.map_one]


/-! ### Eigenvalues -/

/-- A root of unity congruent to 1 modulo p lies in ±1. -/
lemma close_root {z : Qpbar p} (hz : IsOfFinOrder z)
    (h : ‖z - 1‖ ≤ ‖(p.val : Qpbar p)‖) :
    z ^ 2 = 1 := by
  have : NeZero (orderOf z) := ⟨hz.orderOf_pos.ne'⟩
  have hz' := IsPrimitiveRoot.orderOf z
  have hp := norm_p_lt_one p (Qpbar p)
  have hn : ∃ a : ℕ, orderOf z = p.val ^ a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hz.orderOf_pos.ne' fun {d} hd hdvd ↦ ?_⟩
    have hprim := hz'.pow hz.orderOf_pos (Nat.div_mul_cancel hdvd).symm
    by_contra ne
    refine hprim.ne_one hd.one_lt (eq_of_pow_eq_one
      (p.2.coprime_iff_not_dvd.mp ((Nat.coprime_primes p.2 hd).mpr (Ne.symm ne)))
      hprim.pow_eq_one (one_pow _) ?_)
    exact (hz'.ultra_sub_one_le (by rw [pow_right_comm, pow_orderOf_eq_one, one_pow])).trans_lt
      (h.trans_lt hp)
  have htot : Nat.totient (orderOf z) = 1 := by
    obtain ⟨_ | a, e⟩ := hn
    · simp [e]
    have hor := Nat.totient_pos.mpr hz.orderOf_pos
    by_contra ne
    have diff := pow_lt_pow_right_of_lt_one₀ (by simp [p.2.ne_zero]) hp
      (lt_of_le_of_ne hor (Ne.symm ne))
    rw [e] at hz' diff
    rw [pow_one] at diff
    exact diff.not_ge (hz'.ultra_norm_sub_one_pow.ge.trans
      (pow_le_pow_left₀ (by positivity) h _))
  rw [← orderOf_dvd_iff_pow_eq_one]
  rcases Nat.totient_eq_one_iff.mp htot with a|a <;> simp [a]

lemma angle_power {K : Type*} [Field K] [IsAlgClosed K] (m : M₂ K) (hd : Matrix.det m = 1) :
    ∃ z : K, z ≠ 0 ∧ ∀ n : ℕ, Matrix.trace (m ^ n) = z ^ n + (z ^ n)⁻¹ := by
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K m
  have hp n : (z ^ n) ^ 2 - Matrix.trace (m ^ n) * z ^ n + 1 = 0 := by
    have := Matrix.mem_spectrum_iff_isRoot_charpoly.mp (spectrum.pow_mem_pow m n hz)
    simpa [Polynomial.IsRoot, Matrix.charpoly_fin_two, hd] using this
  have hn : z ≠ 0 := by intro e; simpa [e] using hp 1
  refine ⟨z, hn, fun n ↦ mul_right_cancel₀ (pow_ne_zero n hn) ?_⟩
  rw [add_mul, inv_mul_cancel₀ (pow_ne_zero _ hn)]
  linear_combination -(hp n)

lemma finite_angle {K : Type*} [Field K] {z : K} (hz : z ≠ 0) {n : ℕ} (hn : 1 < n)
    (h : z ^ n + (z ^ n)⁻¹ = z + z⁻¹) :
    IsOfFinOrder z := by
  have e : (z ^ n - z) * (z ^ n * z - 1) = 0 := by
    linear_combination (z * z^n) * h - z * (mul_inv_cancel₀ (pow_ne_zero n hz)) +
      z^n * (mul_inv_cancel₀ hz)
  rw [isOfFinOrder_iff_pow_eq_one]
  rcases mul_eq_zero.mp e with hnz | hnz
  · exact ⟨n-1, by omega, mul_right_cancel₀ hz (by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hn.le]
      exact sub_eq_zero.mp hnz)⟩
  · exact ⟨n+1, by omega, (pow_succ _ _).trans (sub_eq_zero.mp hnz)⟩

/-! ### Trace rigidity in det-1 inertia -/

lemma inj_Qpbar (p : Primes) : Function.Injective (algebraMap ℤ_[p] (Qpbar p)) :=
  (FaithfulSMul.algebraMap_injective ℚ_[p] (Qpbar p)).comp Subtype.val_injective

/-- Conditions on our local integral models. -/
structure Base (r : GR (GQp q) ℤ_[p]) : Prop where
  ne : q ≠ p
  continuous : Continuous r
  det : ∀ g ∈ inertia q, r.det g = 1

lemma char_two {A : Type*} [CommRing A] (x : M₂ A) :
    x ^ 2 = Matrix.trace x • x - Matrix.det x • 1 := by
  nontriviality A
  have h := Matrix.aeval_self_charpoly x
  rw [Matrix.charpoly_fin_two, map_add, map_sub, _root_.map_pow, _root_.map_mul,
    Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one] at h
  rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm]
  exact h

lemma tr_sq {A G : Type*} [CommRing A] [Monoid G] (s : GR G A) (g : G) :
    s.tr (g ^ 2) = s.tr g ^ 2 - 2 * (s.det g).val := by
  rw [GR.tr, _root_.map_pow, Units.val_pow_eq_pow_val, char_two, GR.det_apply]
  simp [GR.tr, sq, mul_comm]

namespace Base

variable {r : GR (GQp q) ℤ_[p]} (hr : Base r) {g : GQp q}

include hr

lemma det_val (hg : g ∈ inertia q) : (r g).val.det = 1 :=
  congrArg Units.val (hr.det g hg)

lemma angle (hg : g ∈ inertia q) :
    ∃ z : Qpbar p, z ≠ 0 ∧ ∀ n : ℕ, algebraMap _ _ (r.tr (g^n)) = z^n + (z^n)⁻¹ := by
  let s := r.map (algebraMap _ (Qpbar p))
  obtain ⟨z, hz, ht⟩ := angle_power (s g).val (by
    rw [← s.det_apply, GR.det_map, hr.det g hg, _root_.map_one, Units.val_one])
  refine ⟨z, hz, fun n ↦ ?_⟩
  rw [← GR.tr_map, GR.tr, _root_.map_pow, Units.val_pow_eq_pow_val]
  exact ht n

lemma tr_pow_q (hg : g ∈ inertia q) (hk : red r g = 1) :
    r.tr (g ^ q.val) = r.tr g := by
  obtain ⟨f, hf⟩ := exists_geoFrob q
  have h := wild_kernel hr.ne hr.continuous (hf.inv_conj_wild g hg) (by simp [hk])
  rw [map_div, div_eq_one] at h
  rw [GR.tr, ← h]
  exact r.tr_conj' f g

lemma norm_tr_two (hg : g ∈ inertia q) (hk : red r g = 1) :
    ‖r.tr g - 2‖ ≤ ‖(p.val : Qpbar p)‖ ^ 2 := by
  let m := (r g).val - 1
  have em : PadicInt.toZMod.mapMatrix m = 0 := by
    unfold m
    have e : PadicInt.toZMod.mapMatrix (r g).val = 1 := congrArg Units.val hk
    rw [map_sub, _root_.map_one, e, sub_self]
  have h (i j) : (p.val : ℤ_[p]) ∣ m i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact congrArg (fun a ↦ a i j) em
  have d : (p.val : ℤ_[p])^2 ∣ m.det := by
    rw [Matrix.det_fin_two, sq]
    exact dvd_sub (mul_dvd_mul (h ..) (h ..)) (mul_dvd_mul (h ..) (h ..))
  have t : r.tr g - 2 = -m.det := by
    have e := hr.det_val hg
    simp [GR.tr, m, Matrix.trace_fin_two, Matrix.det_fin_two] at e ⊢
    linear_combination e
  obtain ⟨y, hy⟩ := d
  rw [t, norm_neg, hy, norm_mul, norm_pow, PadicInt.norm_p, Arith.Local.norm_p]
  exact mul_le_of_le_one_right (by positivity) y.norm_le_one

lemma angle_sq_one (hg : g ∈ inertia q) (hk : red r g = 1) {z : Qpbar p} (hz : z ≠ 0)
    (ht : ∀ n : ℕ, algebraMap _ _ (r.tr (g^n)) = z^n + (z^n)⁻¹) :
    z ^ 2 = 1 := by
  have h1 := ht 1
  rw [pow_one, pow_one] at h1
  have hfin := finite_angle hz q.2.one_lt (by rw [← ht, hr.tr_pow_q hg hk, h1])
  have hn : ‖z‖ = 1 := norm_one_of_pow_one (pow_orderOf_eq_one _) hfin.orderOf_pos.ne'
  have hsq : (z - 1)^2 = z * algebraMap _ _ (r.tr g - 2) := by
    rw [map_sub, map_ofNat, h1]
    linear_combination -(mul_inv_cancel₀ hz)
  apply close_root hfin
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [← norm_pow, hsq, norm_mul, hn, one_mul, norm_algebraMap_zp]
  exact hr.norm_tr_two hg hk

lemma tr_sq_of_red (hg : g ∈ inertia q) (hk : red r g = 1) :
    r.tr g ^ 2 = 4 := by
  obtain ⟨z, hz, ht⟩ := hr.angle hg
  have h1 := ht 1
  rw [pow_one, pow_one, inv_eq_of_mul_eq_one_right (by
    simpa only [sq] using hr.angle_sq_one hg hk hz ht)] at h1
  apply inj_Qpbar
  rw [_root_.map_pow, map_ofNat, h1]
  linear_combination 4 * hr.angle_sq_one hg hk hz ht

lemma tr_of_red (hp : p.val ≠ 2) (hg : g ∈ inertia q) (hk : red r g = 1) :
    r.tr g = 2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq (r.tr g) 2 (by rw [hr.tr_sq_of_red hg hk]; ring) with h|h
  · exact h
  have hm : (2 : ZMod p) = -2 := by
    have ht : (red r).tr g = 2 := by simp [GR.tr, hk]
    refine ht.symm.trans ?_
    rw [GR.tr_map, h, map_neg, map_ofNat]
  have hd : p.val ∣ 2 := p.2.dvd_of_dvd_pow (m := 2)
    ((CharP.cast_eq_zero_iff (ZMod p) _ (2^2)).mp (by push_cast; linear_combination hm))
  exact (hp ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hd)).elim

lemma regular (hg : g ∈ inertia q) (ha : r.tr g ^ 2 ≠ 4) :
    ∀ a : ZMod p, (red r g).val ≠ a • 1 := by
  rintro a h
  have hdet : (red r g).val.det = 1 := by
    rw [← GR.det_apply, GR.det_map, hr.det g hg, _root_.map_one, Units.val_one]
  have hs : a ^ 2 = 1 := by simpa [h, Matrix.det_smul] using hdet
  by_cases hp : p.val = 2
  · have he : a = 1 := by
      rcases sq_eq_one_iff.mp hs with ha|ha
      · exact ha
      · have : (2 : ZMod p) = 0 := by
          exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).mpr (by rw [hp])
        linear_combination ha - this
    exact ha (hr.tr_sq_of_red hg (Units.ext (by rw [h, he, one_smul, Units.val_one])))
  have hk : red r (g ^ 2) = 1 := by
    apply Units.ext
    rw [_root_.map_pow, Units.val_pow_eq_pow_val, h, sq, smul_mul_assoc, one_mul, smul_smul,
      ← sq, hs, one_smul, Units.val_one]
  have ht := hr.tr_of_red hp (pow_mem hg _) hk
  rw [tr_sq, hr.det g hg, Units.val_one] at ht
  apply ha
  linear_combination ht

end Base

lemma separation (p : Primes) :
    ∃ n, ∀ (q : Primes) (r s : GR (GQp q) ℤ_[p]), Base r → Base s →
      ∀ g ∈ inertia q, PadicInt.toZModPow n (r.tr g) = PadicInt.toZModPow n (s.tr g) →
        r.tr g = s.tr g := by
  let N := Nat.card (GL (Fin 2) (ZMod p))
  have : NeZero N := ⟨Nat.card_pos.ne'⟩
  let T := algebraMap ℤ_[p] (Qpbar p) ⁻¹'
    Set.range (fun z : rootsOfUnity (N * 2) (Qpbar p) ↦ z.val.val + (z.val.val)⁻¹)
  have hf : T.Finite := (Set.finite_range _).preimage (inj_Qpbar p).injOn
  have hm {q : Primes} {r : GR (GQp q) ℤ_[p]} (hr : Base r) {g} (hg : g ∈ inertia q) :
      r.tr g ∈ T := by
    obtain ⟨z, hz, ht⟩ := hr.angle hg
    have hzN : z ^ (N * 2) = 1 := by
      rw [pow_mul]
      exact hr.angle_sq_one (pow_mem hg N) (by rw [_root_.map_pow]; exact pow_card_eq_one')
        (pow_ne_zero _ hz) (fun n ↦ by rw [← pow_mul, ht, pow_mul])
    exact ⟨rootsOfUnity.mkOfPowEq z hzN, (show _ = z + z⁻¹ by simpa using ht 1).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, Set.InjOn (PadicInt.toZModPow (p := p) n) T := by
    apply Filter.Eventually.exists (f := atTop)
    simp only [Set.InjOn, hf.eventually_all]
    intro x _ y _
    by_cases h : x = y
    · exact Eventually.of_forall fun _ _ ↦ h
    obtain ⟨m, hm⟩ := not_forall.mp (mt PadicInt.ext_of_toZModPow.mp h)
    filter_upwards [eventually_ge_atTop m] with n hn e
    exact (hm (by rw [← PadicInt.zmod_cast_comp_toZModPow m n hn,
      RingHom.comp_apply, RingHom.comp_apply, e])).elim
  exact ⟨n, fun _ _ _ hr hs _ hg ↦ hn (hm hr hg) (hm hs hg)⟩

/-! ### Scalar types -/

/-- Every element of inertia has both eigenvalues the same sign. -/
def Light (r : GR (GQp q) ℤ_[p]) : Prop :=
  ∀ g ∈ inertia q, r.tr g ^ 2 = 4

/-- If light then all those signs are +. -/
def Clear (r : GR (GQp q) ℤ_[p]) : Prop :=
  Light r → ∀ g ∈ inertia q, r.tr g = 2

lemma light_of_unram {r : GR (GQp q) ℤ_[p]} (h : r.Unram) :
    Light r ∧ Clear r := by
  have t g (hg : g ∈ inertia q) : r.tr g = 2 := by simp [GR.tr, h g hg]
  exact ⟨fun g hg ↦ by rw [t g hg]; ring, fun _ ↦ t⟩

lemma Base.light_mul {r : GR (GQp q) ℤ_[p]} (hr : Base r)
    (hl : Light r) {g h : GQp q} (hg : g ∈ inertia q) (hh : h ∈ inertia q) :
    2 * r.tr (g*h) = r.tr g * r.tr h := by
  have e : r.tr ((g^2)*h) = r.tr g * r.tr (g*h) - r.tr h := by
    rw [GR.tr, _root_.map_mul, _root_.map_pow, Units.val_mul, Units.val_pow_eq_pow_val, char_two,
      hr.det_val hg, one_smul, sub_mul, one_mul, smul_mul_assoc, trace_sub, trace_smul]
    simp [GR.tr]
  have hd := hl _ (mul_mem (pow_mem hg 2) hh)
  rw [e] at hd
  have hn : r.tr (g*h) ≠ 0 := by
    intro h0
    have hc := hl _ (mul_mem hg hh)
    rw [h0] at hc
    norm_num at hc
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℤ_[p]) ≠ 0 by norm_num) hn)
  linear_combination hd - r.tr (g*h)^2 * hl _ hg - hl _ hh

lemma Base.light_character {r : GR (GQp q) ℤ_[p]} (hr : Base r) (hl : Light r) :
    ∃ χ : inertia q →* ℤˣ, Continuous χ ∧
      (∀ f : GQp q, ∀ g, χ (MulAut.conjNormal f g) = χ g) ∧
      ∀ g, 2 * (χ g).val = r.tr g.val := by
  choose x hx using show ∀ g : inertia q, ∃ u : ℤˣ, 2 * u.val = r.tr g.val from by
    intro g
    rcases eq_or_eq_neg_of_sq_eq_sq (r.tr g.val) 2 (by rw [hl _ g.prop]; ring) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  have inj : Function.Injective (fun u : ℤˣ ↦ (2 : ℤ_[p]) * u.val) :=
    fun _ _ h ↦ Units.ext (Int.cast_injective (mul_left_cancel₀ two_ne_zero h))
  have hm (g h) : x (g*h) = x g * x h := by
    apply inj
    dsimp only
    rw [hx, Subgroup.coe_mul, Units.val_mul, Int.cast_mul]
    apply mul_left_cancel₀ two_ne_zero
    rw [hr.light_mul hl g.prop h.prop, ← hx, ← hx]
    ring
  refine ⟨MonoidHom.mk' x hm, ?_, fun f g ↦ inj
    ((hx (MulAut.conjNormal f g)).trans ((r.tr_conj f g.val).trans (hx g).symm)), hx⟩
  apply (Continuous.isClosedEmbedding continuous_of_discreteTopology inj).isEmbedding.isInducing.continuous_iff.mpr
  exact ((GR.continuous_tr hr.continuous).comp continuous_subtype_val).congr fun g ↦ (hx g).symm

/-! ### Nonscalar types -/

section
variable {A : Type*} [CommRing A]

lemma polar_two (x y : M₂ A) :
    x * y + y * x =
      Matrix.trace x • y + Matrix.trace y • x +
      (Matrix.trace (x*y) - Matrix.trace x * Matrix.trace y) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma det_shift (x : M₂ A) (a : A) :
    Matrix.det (x - a • 1) = Matrix.det x - a * Matrix.trace x + a^2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

lemma eq_zero_of_commute [IsDomain A] (x y : M₂ A)
    (discr : Matrix.trace x ^ 2 ≠ 4 * Matrix.det x)
    (ht : Matrix.trace y = 0) (hd : Matrix.det y = 0) (hc : y*x = x*y) :
    y = 0 := by
  let z := (2 : A) • x - Matrix.trace x • 1
  have e : z * y = Matrix.trace (x*y) • 1 := by
    dsimp only [z]
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, two_smul]
    nth_rw 2 [← hc]
    rw [polar_two, ht]
    simp
  have t : Matrix.trace (x*y) = 0 := by
    simpa [hd, Matrix.det_smul] using congrArg Matrix.det e.symm
  rw [t, zero_smul] at e
  have h : Matrix.det z • y = 0 := by
    rw [← one_mul y, ← smul_mul_assoc, ← adjugate_mul, mul_assoc, e, mul_zero]
  refine (smul_eq_zero.mp h).resolve_left fun hz ↦ discr ?_
  simp only [z, det_shift, Matrix.det_smul, Matrix.trace_smul, smul_eq_mul,
    Fintype.card_fin] at hz
  linear_combination -hz
end

lemma inertia_commute_red_bar {r : GR (GQp q) (OBar p)} (ne : q ≠ p) (hc : Continuous r)
    {g h : GQp q} (hg : g ∈ inertia q) (hh : h ∈ inertia q)
    (hr : Commute (r.reduceBar g) (r.reduceBar h)) : Commute (r g) (r h) := by
  have e := wild_kernel_bar ne hc (inertia_comm_wild hg hh) (by simp [hr.eq])
  rwa [map_div, div_eq_one, _root_.map_mul, _root_.map_mul] at e

lemma inertia_commute_red {r : GR (GQp q) ℤ_[p]} (ne : q ≠ p) (hc : Continuous r)
    {g h : GQp q} (hg : g ∈ inertia q) (hh : h ∈ inertia q)
    (hr : Commute (red r g) (red r h)) : Commute (r g) (r h) := by
  have e := wild_kernel ne hc (inertia_comm_wild hg hh) (by simp [hr.eq])
  rwa [map_div, div_eq_one, _root_.map_mul, _root_.map_mul] at e

lemma Base.scalar {r : GR (GQp q) ℤ_[p]} (hr : Base r)
    (hl : ¬Light r) {g : GQp q} (hg : g ∈ inertia q) (hk : red r g = 1) :
    ∃ a : ℤ_[p], a^2 = 1 ∧ (r g).val = a • 1 := by
  unfold Light at hl
  push Not at hl
  obtain ⟨h, hh, ht⟩ := hl
  have hc := congrArg Units.val
    (inertia_commute_red hr.ne hr.continuous hg hh (by rw [hk]; exact Commute.one_left _)).eq
  rw [Units.val_mul, Units.val_mul] at hc
  obtain ⟨a, ha, he⟩ : ∃ a : ℤ_[p], a^2 = 1 ∧ (r g).val.trace = 2 * a := by
    rcases eq_or_eq_neg_of_sq_eq_sq (r.tr g) 2
      (by rw [hr.tr_sq_of_red hg hk]; ring) with e | e
    · exact ⟨1, by ring, e.trans (by ring)⟩
    · exact ⟨-1, by ring, e.trans (by ring)⟩
  refine ⟨a, ha, sub_eq_zero.mp (eq_zero_of_commute (r h).val _ ?_ ?_ ?_ ?_)⟩
  · rw [hr.det_val hh, mul_one]
    exact ht
  · simp [he, mul_comm]
  · rw [det_shift, hr.det_val hg, he]
    linear_combination -ha
  · rw [sub_mul, hc, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- For odd residue characteristic a quadratic character of a closed
subgroup of inertia is determined by whether or not it is trivial. -/
lemma chi_unique {A : Type*} [CommRing A] [IsDomain A] [TopologicalSpace A] [T2Space A]
    (ne : q.val ≠ 2) {H : Subgroup (GQp q)} (hc : IsClosed (H : Set (GQp q))) (hi : H ≤ inertia q)
    (b c : H →* A) (bc : Continuous b) (cc : Continuous c)
    (bs : ∀ g, b g ^ 2 = 1) (cs : ∀ g, c g ^ 2 = 1)
    (ht : (∀ g, b g = 1) ↔ (∀ g, c g = 1)) :
    ∀ g, b g = c g := by
  obtain ⟨t, htame⟩ := exists_tame_generator H hc hi
  have wild_eq (x : H →* A) (xc : Continuous x) (xs : ∀ g, x g ^ 2 = 1)
      (g h : H) (hd : g.val / h.val ∈ wild q) :
      x g = x h := by
    have hw : Tendsto (fun n : ℕ ↦ (g/h) ^ q.val ^ n) atTop (𝓝 1) :=
      tendsto_subtype_rng.mpr (tendsto_wild_pow hd)
    have xp n : x ((g/h) ^ q.val ^ n) = x (g/h) := by
      obtain ⟨m, hm⟩ := (q.2.odd_of_ne_two ne).pow (n := n)
      rw [_root_.map_pow, hm, pow_succ, pow_mul, xs, one_pow, one_mul]
    have t := (xc.tendsto _).comp hw
    simp only [Function.comp_def, _root_.map_one, xp] at t
    have xw := tendsto_nhds_unique tendsto_const_nhds t
    exact (congrArg x (div_mul_cancel g h).symm).trans (by rw [_root_.map_mul, xw, one_mul])
  have single (x : H →* A) (xc : Continuous x) (xs : ∀ g, x g ^ 2 = 1) (e : x t = 1)
      (g : H) : x g = 1 := by
    obtain ⟨y, hy, hd⟩ := htame g
    rw [wild_eq x xc xs g y hd]
    refine closure_minimal ?_ (isClosed_eq xc continuous_const) hy
    rintro _ ⟨n,rfl⟩
    change x (t ^ n) = 1
    rw [_root_.map_pow, e, one_pow]
  have e : b t = c t := by
    rcases sq_eq_one_iff.mp (bs t) with eb|eb
    · exact eb.trans (ht.mp (single b bc bs eb) _).symm
    rcases sq_eq_one_iff.mp (cs t) with ec|ec
    · exact (ht.mpr (single c cc cs ec) _).trans ec.symm
    · exact eb.trans ec.symm
  intro g
  obtain ⟨y, hy, hd⟩ := htame g
  rw [wild_eq b bc bs g y hd, wild_eq c cc cs g y hd]
  refine closure_minimal ?_ (isClosed_eq bc cc) hy
  rintro _ ⟨n,rfl⟩
  change b (t ^ n) = c (t ^ n)
  rw [_root_.map_pow, _root_.map_pow, e]

end OAI.NumberTheory.Transcendence.Modularity.Seed
