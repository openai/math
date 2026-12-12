module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.RingTheory.ZMod.UnitsCyclic
-- For the private Kummer and character helpers.
import all OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

/-!
# Kummer openness with polynomial bounds

We reuse the central-element argument and the duality calculation
of `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer` (including adapting portions of code
from there). Here we only need 2-power levels. We sharpen the cyclotomic
image bound and the cost of combining the two shifts; in place of Northcott
we use `Separation` and a pigeonhole argument in the exponents.

* `cyclo`: over the rational function field we get the full action, by
  homogeneity of the algebraically closed field. Lift the principal-unit
  generator 5 and take a small positive power returning to the finite
  extension by pigeonhole.
* `pure_shift`: one cyclotomic action (close scalar) suffices to
  descend the characters testing the Kummer image.
* `joint`: first realize the cyclotomic action by a large power,
  then correct by a pure shift.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open IntermediateField

variable {m : ℕ} {A : Fin m → ℂ}

local notation "K" => adjoin ℚ (Set.range A)

private theorem primitive_move (hA : AlgebraicIndependent ℚ A)
    {n : ℕ} (hn : 0 < n) {x y : ℂ} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    ∃ σ : Gal(ℂ/K), σ x = y := by
  have hxy : IsConjRoot ℚ x y := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hx hn,
      ← Polynomial.cyclotomic_eq_minpoly_rat hy hn]
  have ix : IsIntegral ℚ x := (hx.isIntegral hn).tower_top
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton x)
    ((algHomAdjoinIntegralEquiv ℚ ix).symm
      ⟨y, (isConjRoot_iff_mem_minpoly_aroots ix).mp hxy⟩)
  have eq : σ x = y := (hσ (AdjoinSimple.gen ℚ x)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen ..)
  let E := algebraicClosure ℚ ℂ
  have mem : y ∈ E := mem_algebraicClosure_iff.mpr (hxy.isIntegral ix).isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := algebraicClosure.isAlgebraic ℚ ℂ
  obtain ⟨τ, hτ⟩ := Fields.exists_auto_ai
    ((hA.map σ.toAlgHom.injective.injOn).extendScalars E) (hA.extendScalars E)
  let ρ := σ.trans (τ.restrictScalars ℚ)
  have fix : ρ.toAlgHom.comp (K).val = (K).val :=
    adjoin_algHom_ext _ (by rintro _ ⟨i, rfl⟩; exact hτ i)
  refine ⟨{ ρ.toRingEquiv with commutes' := DFunLike.congr_fun fix }, ?_⟩
  change τ (σ x) = y
  rw [eq]
  exact τ.commutes ⟨_, mem⟩

public theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  have odd (k : ℕ) (hk : Odd k) : k ≤ k.totient ^ 2 := by
    induction k using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp =>
      rw [Nat.totient_prime hp]
      have h2 := hp.two_le
      have h3 : 3 ≤ p := by obtain ⟨_, rfl⟩ := hk; omega
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p), show 2 ≤ p-1 by omega]
    | mul a b ha hb =>
      obtain ⟨oa, ob⟩ := Nat.odd_mul.mp hk
      apply (Nat.mul_le_mul (ha oa) (hb ob)).trans
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative ..) _
  obtain rfl | hn := eq_or_ne n 0
  · simp
  obtain ⟨k, m, om, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [Nat.totient_mul (om.coprime_two_left.pow_left k), mul_pow, ← mul_assoc]
  apply Nat.mul_le_mul _ (odd m om)
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 from rfl,
      mul_one, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

variable {F : IntermediateField ℚ ℂ} {H : ℕ}

public theorem collision {L : IntermediateField ℚ ℂ} (le : L ≤ F) (rk : L.relrank F ≤ H)
    {ι : Type} [Fintype ι] (hi : H < Fintype.card ι) (σ : ι → Gal(ℂ/L)) :
    ∃ i j : ι, i ≠ j ∧ ∀ x ∈ F, σ i x = σ j x := by
  let E := extendScalars le
  rw [relrank_eq_rank_of_le le] at rk
  have : Module.Finite L E := Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt rk Cardinal.natCast_lt_aleph0)
  have bm : Fintype.card (E →ₐ[L] ℂ) ≤ H := by
    rw [AlgHom.card, ← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
    exact rk
  obtain ⟨i, j, ne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (σ i).toAlgHom.comp E.val) (bm.trans_lt hi)
  exact ⟨i, j, ne, fun x hx => DFunLike.congr_fun h ⟨x, hx⟩⟩

public theorem order_bound (hA : AlgebraicIndependent ℚ A)
    (le : K ≤ F) (rk : (K).relrank F ≤ H) {x : ℂ} (hx : x ∈ F)
    (ht : IsOfFinOrder x) : orderOf x ≤ 2 * H ^ 2 := by
  apply (le_two_mul_totient_sq _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hp := IsPrimitiveRoot.orderOf x
  rw [← hp.card_primitiveRoots, ← Fintype.card_coe]
  by_contra! h
  choose σ hσ using fun y : primitiveRoots (orderOf x) ℂ =>
    primitive_move hA ht.orderOf_pos hp ((mem_primitiveRoots ht.orderOf_pos).mp y.property)
  obtain ⟨i, j, ne, he⟩ := collision le rk h σ
  exact ne (Subtype.ext (by rw [← hσ, ← hσ, he x hx]))

/-! ## Principal units modulo powers of two -/

theorem exists_pow_five {c : ℕ} (hc : c ≡ 1 [MOD 4]) (n : ℕ) :
    ∃ k : ℕ, 5 ^ k ≡ c [MOD 2 ^ (n + 2)] := by
  let M := 2 ^ (n + 2)
  let idx (x : ℕ) : Fin (2 ^ n) := ⟨x % M / 4, by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    exact (Nat.mod_lt x (by unfold M; positivity)).trans_le (le_of_eq (pow_add ..))⟩
  have key {x y : ℕ} (hx : x ≡ 1 [MOD 4]) (hy : y ≡ 1 [MOD 4])
      (e : idx x = idx y) : x ≡ y [MOD M] := by
    have d : 4 ∣ M := pow_dvd_pow 2 (Nat.le_add_left 2 n)
    unfold Nat.ModEq at hx hy ⊢
    have := Nat.mod_mod_of_dvd x d
    have := Nat.mod_mod_of_dvd y d
    have eq : x % M / 4 = y % M / 4 := congrArg Fin.val e
    omega
  have h (i : ℕ) : 5 ^ i ≡ 1 [MOD 4] := by
    simpa using (show 5 ≡ 1 [MOD 4] from rfl).pow i
  have inj : Function.Injective (fun i : Fin (2 ^ n) => idx (5 ^ i.val)) := by
    intro i j e
    have eq := (ZMod.natCast_eq_natCast_iff ..).mpr (key (h _) (h _) e)
    unfold M at eq
    push_cast at eq
    apply Fin.ext
    refine pow_injOn_Iio_orderOf ?_ ?_ eq <;>
      rw [Set.mem_Iio, ZMod.orderOf_five] <;> exact Fin.isLt _
  obtain ⟨i, e⟩ := Finite.surjective_of_injective inj (idx c)
  exact ⟨i.val, key (h _) hc e⟩

theorem small_gcd {t b : ℕ} (ht : 0 < t) (hle : t ≤ 2 ^ b) (n : ℕ) :
    t.gcd (2 ^ n) ∣ 2 ^ b := by
  obtain ⟨j, -, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right t (2 ^ n))
  rw [eq]
  apply pow_dvd_pow
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2), ← eq]
  exact (Nat.le_of_dvd ht (Nat.gcd_dvd_left ..)).trans hle

/-- A power of the standard generator (with small positive exponent)
still generates all sufficiently deep principal units. -/
theorem power_generator {t b c : ℕ} (ht : 0 < t) (hle : t ≤ 2 ^ b)
    (hc : c ≡ 1 [MOD 2 ^ (b + 2)]) (n : ℕ) :
    ∃ j : ℕ, 5 ^ (t * j) ≡ c [MOD 2 ^ n] := by
  let d := n + b + 1
  have hd : b < d := by dsimp [d]; omega
  obtain ⟨k, hk⟩ := exists_pow_five (hc.of_dvd (pow_dvd_pow 2 (Nat.le_add_left ..))) d
  have hkb := (hk.of_dvd (pow_dvd_pow 2 (Nat.add_le_add_right hd.le 2))).trans hc
  have dvd : 2 ^ b ∣ k := by
    rw [← ZMod.orderOf_five, orderOf_dvd_iff_pow_eq_one]
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hkb
  have sg := small_gcd ht hle d
  have hlt := (Nat.le_of_dvd (pow_pos (by decide) _) sg).trans_lt
    (Nat.pow_lt_pow_right (by decide) hd)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
  obtain ⟨s, hs⟩ := sg.trans dvd
  have eq : t * (m * s) ≡ k [MOD 2 ^ d] := by
    rw [hs, ← mul_assoc]
    exact Nat.ModEq.mul_right _ (hm.trans (Nat.mod_eq_of_lt hlt).symm)
  refine ⟨m * s, Nat.ModEq.of_dvd
    (pow_dvd_pow 2 (show n ≤ d + 2 by dsimp [d]; omega)) (.trans ?_ hk)⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have one := pow_orderOf_eq_one (5 : ZMod (2 ^ (d + 2)))
  rw [ZMod.orderOf_five] at one
  unfold Nat.ModEq at eq
  rw [pow_eq_pow_mod _ one, eq, ← pow_eq_pow_mod k one]

/-! ## Cyclotomic shift -/

def ExpChar (n c : ℕ) (σ : Gal(ℂ/F)) : Prop :=
  ∀ ξ : ℂ, ξ ^ (2 ^ n : ℕ) = 1 → σ ξ = ξ ^ c

lemma ExpChar.pow {n c : ℕ} {σ : Gal(ℂ/F)} (h : ExpChar n c σ) (j : ℕ) :
    ExpChar n (c ^ j) (σ ^ j) := by
  intro ξ hξ
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h _ hξ, map_pow, ih, ← pow_mul, pow_succ]

theorem cyclo (hA : AlgebraicIndependent ℚ A)
    (le : K ≤ F) (rk : (K).relrank F ≤ H) {d : ℕ} (hd : H ≤ 2 ^ d)
    (n b : ℕ) {c : ℕ} (hc : c ≡ 1 [MOD 2 ^ (d + b + 2)]) :
    ∃ σ : Gal(ℂ/F), ExpChar n c (σ ^ (2 ^ b : ℕ)) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (2 ^ n)
  obtain ⟨σ, hσ⟩ := primitive_move hA (by positivity) hζ
    (hζ.pow_of_coprime 5 ((by decide : Nat.Coprime 5 2).pow_right _))
  have five : ExpChar n 5 σ := by
    intro ξ hξ
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, hσ, pow_right_comm]
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (H + 1), i.val < j.val ∧
      ∀ x ∈ F, (σ ^ i.val) x = (σ ^ j.val) x := by
    obtain ⟨i, j, ne, h⟩ := collision le rk (by simp)
      (fun i : Fin (H + 1) => σ ^ i.val)
    rcases ne.lt_or_gt with hij | hji
    · exact ⟨i, j, hij, h⟩
    · exact ⟨j, i, hji, fun x hx => (h x hx).symm⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij.le
  rw [ht, pow_add] at he
  have fix (x : F) : (σ ^ t) x.val = x.val := by
    have e := he x.val x.property
    rw [AlgEquiv.mul_apply] at e
    exact (σ ^ i.val).injective e.symm
  let τ : Gal(ℂ/F) := { (σ ^ t).toRingEquiv with commutes' := fix }
  have hτ : ExpChar n (5 ^ t) τ := fun ξ hξ => five.pow t ξ hξ
  have tpos : 0 < t := by omega
  have bound : t * 2 ^ b ≤ 2 ^ (d + b) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s, hs⟩ := power_generator (by positivity) bound hc n
  unfold Nat.ModEq at hs
  refine ⟨τ ^ s, fun ξ hξ => ?_⟩
  rw [pow_right_comm, ((hτ.pow (2 ^ b)).pow s) _ hξ, ← pow_mul, ← pow_mul,
    ← mul_assoc, pow_eq_pow_mod _ hξ, hs, ← pow_eq_pow_mod _ hξ]

/-! ## Kummer shift -/

lemma pow_invariant {n : ℕ} {x : ℂ} (hx : x ^ n ∈ F) (σ : Gal(ℂ/F)) :
    σ x ^ n = x ^ n := by
  rw [← map_pow]
  exact σ.commutes ⟨_, hx⟩

lemma pow_iter (b : ℕ) (σ : Gal(ℂ/F)) {x : ℂ} (hx : x ^ (2 ^ b : ℕ) ∈ F) :
    (σ ^ (2 ^ b : ℕ)) x = x := by
  induction b generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at *
    exact σ.commutes ⟨_, hx⟩
  | succ b ih =>
    rw [pow_succ', pow_mul] at hx
    have h := ih hx
    rw [map_pow] at h
    rw [pow_succ, pow_mul, pow_two, AlgEquiv.mul_apply]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e | e
    · rw [e, e]
    · rw [e, map_neg, e, neg_neg]

lemma shift_iter (b : ℕ) (σ : Gal(ℂ/F)) {n : ℕ} {z : ℂ} (hz : z ^ n ∈ F) (nz : z ≠ 0) :
    ∃ ξ : ℂ, ξ ^ n = 1 ∧ (σ ^ (2 ^ b : ℕ)) z = z * ξ ^ (2 ^ b : ℕ) := by
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by positivity : 0 < 2 ^ b)
  rw [pow_right_comm] at hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact nz (zero_pow (by positivity))
  refine ⟨(σ ^ (2 ^ b : ℕ)) x / x, ?_, ?_⟩
  · rw [div_pow, ← map_pow, pow_iter b σ hz, div_self (pow_ne_zero _ hx)]
  · rw [div_pow, ← map_pow, mul_div_cancel₀ _ nz]

open OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

/-- Descent in the abelian extension, as in `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer.descend_power`. -/
lemma descend {n B : ℕ} {σ : Gal(ℂ/F)} (hσ : ExpChar n (B + 1) σ)
    {y : ℂ} (hy : y ≠ 0) (hyn : y ^ (2 ^ n : ℕ) ∈ F)
    (h : ∀ τ : rootFix F ℂ, τ.val y = y) :
    ∃ x ∈ F, x ^ (2 ^ n : ℕ) = (y ^ (2 ^ n : ℕ)) ^ B := by
  refine ⟨y ^ (B + 1) / σ y, (Fields.fixed_iff_mem F _).mp ?_, ?_⟩
  · intro τ
    have hroot : (τ y / y) ^ (2 ^ n : ℕ) = 1 := by
      rw [div_pow, pow_invariant hyn, div_self (pow_ne_zero _ hy)]
    have he := hσ _ hroot
    rw [map_div₀, div_pow, div_eq_div_iff (by simp [hy]) (by simp [hy])] at he
    rw [map_div₀, map_pow, rootFix_commute ℂ y h σ τ,
      div_eq_div_iff (by simp [hy]) (by simp [hy]), ← he]
    exact mul_comm _ _
  · rw [div_pow, pow_right_comm y, pow_invariant hyn, pow_succ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

variable {ι : Type} [Fintype ι] {a : ι → ℂ} {R : ℕ}

/-- Pure Kummer shifts. Duality proof adapted from `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer.kummer`. -/
theorem pure_shift (sep : Separated F a R) (hi : Free a) {N B s : ℕ}
    {σ₀ : Gal(ℂ/F)} (hc : ExpChar N (B + 1) σ₀)
    (hs : B * R ^ (Fintype.card ι + 1) ≤ 2 ^ s)
    (hB : 0 < B) :
    let D := 2 ^ s
    let n := 2 ^ N
    ∀ b : ι → ℂ, (∀ i, b i ^ n = a i) →
      ∀ y : ι → ℂ, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(ℂ/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : ℂ, z ^ m = 1 → σ z = z) := by
  intro D n b hb y hy
  have hn : 0 < n := by dsimp [n]; positivity
  have ha := sep.nz
  let a' (i : ι) : F := ⟨_, sep.mem i⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom ℂ a' b hb0 hb
  let v : ι → rootsOfUnity n ℂ := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  -- Dualize the range problem.
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character ℂ ((Units.coeHom ℂ).comp φ)
  change ∀ z, (φ z : ℂ) = ∏ i, ((z i).val : ℂ) ^ e i at he'
  -- The radical with these exponents is fixed over the cyclotomic tower.
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = ∏ i, a i ^ e i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb]
  have hum : u ^ n ∈ F := by
    rw [hun]
    exact prod_mem fun i _ => pow_mem (sep.mem i) _
  have fixed (σ : rootFix F ℂ) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx, hx'⟩ := descend hc hu hum fixed
  have hx'' : x ^ n = ∏ i, a i ^ (e i * B) := by
    simp only [pow_mul, Finset.prod_pow]
    rw [← hun]
    exact hx'
  obtain ⟨t, ht, ht', hden⟩ := sep.denominator hi hx hn _ hx''
  -- Descending and using the denominator bound forces n ∣ D * e i.
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ : n ∣ e i * D := by
    apply dvd_trans _ (mul_dvd_mul_left _ (small_gcd (Nat.mul_pos hB ht)
      ((Nat.mul_le_mul_left _ ht').trans hs) N))
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (by rw [← mul_assoc]; exact hden i) (dvd_mul_left ..)
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]

/-- Joint shift. First choose the cyclotomic action, by a large
power (to control low bits of the Kummer shifts). Then adjust by a
pure shift. -/
theorem joint (hA : AlgebraicIndependent ℚ A)
    (le : K ≤ F) (rk : (K).relrank F ≤ H)
    (sep : Separated F a R) (hi : Free a)
    {d s : ℕ} (hd : H ≤ 2 ^ d)
    (hs : 2 ^ (d + 2) * R ^ (Fintype.card ι + 1) ≤ 2 ^ s)
    (n : ℕ) (z : ι → ℂ) (hz : ∀ i, z i ^ (2 ^ n : ℕ) = a i)
    (c : ℕ) (hc : c ≡ 1 [MOD 2 ^ (d + s + 2)])
    (y : ι → ℂ) (hy : ∀ i, y i ^ (2 ^ n : ℕ) = 1) :
    ∃ σ : Gal(ℂ/F), ExpChar n c σ ∧
      ∀ i, σ (z i) = z i * y i ^ (2 ^ (d + s + 2) : ℕ) := by
  obtain ⟨σ₀, h₀⟩ := cyclo hA le rk hd n 0 (c := 2 ^ (d + 2) + 1)
    (by simp [Nat.ModEq])
  obtain ⟨σ, hσ⟩ := cyclo hA le rk hd n s hc
  let τ := σ ^ (2 ^ s : ℕ)
  have hzm (i) : z i ^ (2 ^ n : ℕ) ∈ F := by rw [hz]; exact sep.mem i
  have nz (i) : z i ≠ 0 := by
    intro h
    exact sep.nz i (by rw [← hz, h, zero_pow (by positivity)])
  choose ξ hξ hτ using fun i => shift_iter s σ (hzm i) (nz i)
  obtain ⟨ρ, hρ, hfix⟩ := pure_shift sep hi h₀ hs (by positivity) (fun i => τ (z i))
    (fun i => (pow_invariant (hzm i) τ).trans (hz i))
    (fun i => y i ^ (2 ^ (d + 2) : ℕ) / ξ i)
    (fun i => by rw [div_pow, hξ, div_one, pow_right_comm, hy, one_pow])
  refine ⟨ρ * τ, fun x hx => ?_, fun i => ?_⟩
  · rw [AlgEquiv.mul_apply, hfix (2 ^ n) (by positivity)]
    · exact hσ _ hx
    · rw [← map_pow, hx, map_one]
  · have h : ξ i ≠ 0 := by
      intro e
      simpa [e, zero_pow (by positivity : (2 ^ n : ℕ) ≠ 0)] using hξ i
    rw [AlgEquiv.mul_apply, hρ]
    unfold τ
    rw [hτ, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h), ← pow_mul,
      ← pow_add, add_right_comm]

private lemma round_up (x : ℕ) (hx : 1 ≤ x) : ∃ n : ℕ, x ≤ 2 ^ n ∧ 2 ^ n ≤ x * 2 := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx (by decide : 1 < 2)
  exact ⟨n + 1, hn'.le, by rw [pow_succ]; exact Nat.mul_le_mul_right _ hn⟩

public theorem Estimates.of_estimates (gap : Separation) : Estimates := by
  constructor
  intro m I _
  let k := Fintype.card I
  obtain ⟨C, hc⟩ := gap m k
  refine ⟨4 + (4 + C * (k + 1) + 1), ?_⟩
  intro H A F y hH hA le rk ym yn ys
  have sep (J : Finset I) : Separated F (fun i : J => y i) (H ^ C) :=
    hc H A F hH hA le rk (Fintype.card_subtype_le _) _
      (fun i => ym i) (fun i => yn i) (fun i => ys i)
  obtain ⟨J, hi, he⟩ := exists_basis sep
  refine ⟨J, hi, fun i => ?_, ?_⟩
  · obtain ⟨d, hd, hd', e, he', eq⟩ := he i
    have h : (H ^ C) ^ (k + 1) ≤ H ^ (4 + (4 + C * (k + 1) + 1)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨d, hd, hd'.trans h, e, fun j => (he' j).trans h, eq⟩
  · have hpos : 0 < H := by omega
    obtain ⟨d, hd, hd'⟩ := round_up H hpos
    have h4 : 2 ^ (d + 2) ≤ H ^ 4 := by
      rw [pow_add, show 4 = 2 + 2 from rfl, pow_add]
      exact Nat.mul_le_mul (hd'.trans (by rw [sq]; gcongr)) (by gcongr)
    obtain ⟨s, hs, hs'⟩ := round_up (2 ^ (d + 2) * (H ^ C) ^ (Fintype.card (↥J) + 1))
      (by apply Nat.succ_le_of_lt; positivity)
    refine ⟨d + s + 2, ?_, joint hA le rk (sep J) hi hd hs⟩
    rw [add_right_comm, pow_add, pow_add H]
    apply Nat.mul_le_mul h4
    apply hs'.trans
    rw [pow_succ H, pow_add H, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul h4 (Nat.pow_le_pow_right (by positivity)
      (Nat.succ_le_succ (Fintype.card_subtype_le _)))) hH

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
