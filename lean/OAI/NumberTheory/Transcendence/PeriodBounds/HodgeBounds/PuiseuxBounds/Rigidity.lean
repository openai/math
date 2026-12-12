module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Wind
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Track
public import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Rigidity against one loop

For a finite p-group G, any two unramified representations to G
agreeing on one "once around"-like element of Galois will agree
up to shrinking the band by the factor ‖#G‖².

Hence such a representation becomes Kummer.

 This is the common engine of
the isomorphism extension theorem and the convergence estimates.
-/

noncomputable section

open Function Subgroup

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Band

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Ω : Type} [Field Ω]
  {U V W : Band K} {j : U.A →+* Ω} {i : V.A →+* Ω}

@[expose] public def Sees (j : U.A →+* Ω) (i : V.A →+* Ω) : Prop :=
  ∃ h : U ≤ V, j.comp (clip h).toRingHom = i

public lemma Sees.le (h : Sees j i) : fixes j ≤ fixes i :=
  let ⟨_, e⟩ := h; fixes_le _ e

lemma Sees.inj (h : Sees j i) (hj : Injective j) : Injective i := by
  obtain ⟨l, rfl⟩ := h
  exact hj.comp (clip_injective l)

/-- Suitable "once around" element: moves a p-th root of the coordinate. -/
@[expose] public def Pilot (p : ℕ) (γ : fixes j) : Prop :=
  ∃ x : Ω, x ^ p = j U.X ∧ γ.val x ≠ x

public lemma Pilot.mono {p : ℕ} {γ : fixes j} (h : Pilot p γ) (s : Sees j i) :
    Pilot p (inclusion s.le γ) := by
  obtain ⟨l, rfl⟩ := s
  obtain ⟨x, e, ne⟩ := h
  exact ⟨x, by simpa using e, ne⟩

variable [CharZero K]

public instance : CharZero U.A :=
  charZero_of_injective_algebraMap (algebraMap K U.A).injective

variable [IsAlgClosed K]

lemma prim (U : Band K) (n : ℕ) [NeZero n] :
    ∃ ζ : U.A, IsPrimitiveRoot ζ n := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _
    (Polynomial.degree_cyclotomic_pos n K (NeZero.pos n)).ne'
  exact ⟨_, (Polynomial.isRoot_cyclotomic_iff.mp hx).map_of_injective
    (algebraMap K U.A).injective⟩

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

lemma pilot_root [IsAlgClosed Ω] (hj : Injective j) {x}
    (e : x ^ p = j U.X) : ∃ γ : fixes j, γ.val x ≠ x := by
  by_contra! fixed
  let := j.toAlgebra
  have int : IsIntegral U.A x := .of_pow hp.out.pos (by rw [e]; exact isIntegral_algebraMap)
  obtain ⟨z, rfl⟩ := fixed_integral hj int fixed
  rw [← map_pow] at e
  exact no_root _ hp.out.one_lt _ (hj e)

public theorem pilot [IsAlgClosed Ω] (hj : Injective j) :
    ∃ γ : fixes j, Pilot p γ := by
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (j U.X) hp.out.pos
  obtain ⟨γ, h⟩ := pilot_root hj e
  exact ⟨γ, x, e, h⟩

lemma root_fixed (hj : Injective j) {n : ℕ} [NeZero n]
    {a : Ω} (ha : a ^ n = 1) (σ : fixes j) : σ.val a = a := by
  obtain ⟨ζ, hζ⟩ := prim U n
  obtain ⟨m, -, rfl⟩ := (hζ.map_of_injective hj).eq_pow_of_pow_eq_one ha
  rw [map_pow, σ.property]

private lemma mix (x : Ω) (n : ℤ) (p : ℕ) : (x ^ n) ^ p = (x ^ p) ^ n := by
  simpa using zpow_comm x n (p : ℤ)

omit [IsAlgClosed K] [CharZero K] in
lemma root_neq {n : ℕ} [NeZero n] {x}
    (ex : x ^ n = j U.X) : x ≠ 0 :=
  fun e => (U.X.isUnit.map j).ne_zero (by rw [← ex, e, zero_pow (NeZero.ne n)])

omit [IsAlgClosed K] [CharZero K] in
lemma rot {n : ℕ} {x} (ex : x ^ n = j U.X) (σ : fixes j) :
    (σ.val x / x) ^ n = 1 := by
  rw [div_pow, ← map_pow, ex, σ.property, div_self (U.X.isUnit.map j).ne_zero]

omit [IsAlgClosed K] [CharZero K] in
lemma fixed_power {γ : fixes j} {x} (ex : x ^ p = j U.X) (hne : γ.val x ≠ x)
    {n : ℤ} (h : γ.val (x ^ n) = x ^ n) (σ : fixes j) : σ.val (x ^ n) = x ^ n := by
  have gen := IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime (rot ex γ) (mt (div_eq_one_iff_eq (root_neq ex)).mp hne))
  have z := zpow_ne_zero n (root_neq ex)
  obtain ⟨m, -, e⟩ := gen.eq_pow_of_pow_eq_one (rot ex σ)
  rw [map_zpow₀, ← div_eq_one_iff_eq z, ← div_zpow, ← e,
    ← mix, div_zpow, ← map_zpow₀, h, div_self z, one_pow]

lemma fixed_monomial (hj : Injective j) {γ : fixes j} (hγ : Pilot p γ)
    {y : Ω} (hy : y ≠ 0) (hy' : γ.val y = y)
    {n : ℤ} {f : U.A} (he : y ^ p = j (f ^ p * ↑(U.X ^ n)))
    (σ : fixes j) : σ.val y = y := by
  obtain ⟨x, ex, hne⟩ := hγ
  have he' : (j f * x ^ n) ^ p = y ^ p := by
    have ze : j ↑(U.X ^ n) = j U.X ^ n := by
      change (↑(Units.map j.toMonoidHom (U.X ^ n)) : Ω) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      rfl
    rw [mul_pow, mix, ex, he, map_mul, map_pow, ze]
  let a := j f * x ^ n / y
  have ha : a ^ p = 1 := by rw [div_pow, he', div_self (pow_ne_zero _ hy)]
  have nez : a ≠ 0 := by
    intro e
    rw [e, zero_pow hp.out.ne_zero] at ha
    exact zero_ne_one ha
  have ey : j f * x ^ n = a * y := (div_mul_cancel₀ _ hy).symm
  have hf := left_ne_zero_of_mul (ey.symm ▸ mul_ne_zero nez hy)
  have fixed := congrArg γ.val ey
  rw [map_mul, γ.property, map_mul, root_fixed hj ha, hy', ← ey] at fixed
  have eq := congrArg σ.val ey
  rw [map_mul, σ.property, map_mul, root_fixed hj ha,
    fixed_power ex hne (mul_left_cancel₀ hf fixed), ey] at eq
  exact mul_left_cancel₀ nez eq.symm

variable [IsAlgClosed Ω]

variable {G : Type} [Group G]

-- From FillingProof, extracted and reused in prime_step.
lemma delta_root (inj : Injective j)
    (ρ τ : fixes j →* G) (ht : Tracked ρ) (hu : Tracked τ)
    (Z : Subgroup G) (hz : Z ≤ center G) (hc : Nat.card Z = p)
    (hz' : ∀ σ, ρ σ * (τ σ)⁻¹ ∈ Z) :
    ∃ (u : U.Aˣ) (y : Ω), y ^ p = j u ∧ ∀ σ : fixes j, σ.val y = y ↔ ρ σ = τ σ := by
  let δ : fixes j →* Z := {
    toFun σ := ⟨_, hz' σ⟩
    map_one' := Subtype.ext (by simp)
    map_mul' a b := Subtype.ext (by
      change ρ _ * _ = (_ * _) * _
      have := mem_center_iff.mp (hz (hz' b)) (τ a)⁻¹
      rw [map_mul, map_mul, mul_inv_rev, mul_assoc, mul_assoc (ρ a), this, mul_assoc])
  }
  let e : Z ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hc (by simp [Nat.card_eq_fintype_card])
  have tr : Tracked (e.toMonoidHom.comp δ) :=
    (ht.pair hu).mono fun a b h => congrArg e (Subtype.ext (by
      obtain ⟨ea, eb⟩ := Prod.mk.inj h
      simp [δ, ea, eb]))
  obtain ⟨ζ, hζ⟩ := prim U p
  obtain ⟨u, y, hu, sq, h⟩ := tr.kummer inj hζ
  refine ⟨hu.unit, y, sq, fun σ => (h σ).symm.trans ?_⟩
  change e (δ σ) = _ ↔ _
  rw [EmbeddingLike.map_eq_one_iff, Subtype.ext_iff]
  exact mul_inv_eq_one

lemma prime_step (h : Inside U V (‖(p : K)‖ ^ 2))
    (hj : Injective j) (s : Sees j i) {γ : fixes j} (hγ : Pilot p γ)
    (ρ π : fixes i →* G) (ht : Tracked ρ) (hu : Tracked π)
    (hd : ρ (inclusion s.le γ) = π (inclusion s.le γ))
    (Z : Subgroup G) (hz : Z ≤ center G) (hc : Nat.card Z = p)
    (hz' : ∀ σ, ρ σ * (π σ)⁻¹ ∈ Z)
    (σ : fixes j) : ρ (inclusion s.le σ) = π (inclusion s.le σ) := by
  obtain ⟨r, y, ey, iff_y⟩ := delta_root (s.inj hj) ρ π ht hu Z hz hc hz'
  have hr := r.isUnit
  obtain ⟨n, f, ef⟩ := h.root hp.out.pos r hr
  have hy : y ≠ 0 := fun e => (hr.map i).ne_zero (by rw [← ey, e, zero_pow hp.out.ne_zero])
  have ey' : y ^ p = j (f ^ p * ↑(U.X ^ n)) := by
    obtain ⟨l, eq⟩ := s
    rw [ey, ← ef, ← eq]
    rfl
  exact (iff_y _).mp (fixed_monomial hj hγ hy ((iff_y _).mpr hd) ey' σ)

variable [Finite G]

lemma central {n : ℕ} (c : Nat.card G = p ^ (n+1)) :
    ∃ Z : Subgroup G, Z ≤ center G ∧ Nat.card Z = p := by
  obtain ⟨m, hm, em⟩ := IsPGroup.card_center_eq_prime_pow c (Nat.succ_pos _)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (em.symm ▸ dvd_pow_self p hm.ne')
  refine ⟨zpowers (x : G), zpowers_le.mpr x.property, ?_⟩
  simpa [Nat.card_zpowers] using! hx

public theorem rigidity (h : Inside U V (‖(Nat.card G : K)‖ ^ 2))
    (hg : IsPGroup p G)
    (hj : Injective j) (s : Sees j i) {γ : fixes j} (hγ : Pilot p γ)
    (ρ π : fixes i →* G) (ht : Tracked ρ) (hu : Tracked π)
    (hd : ρ (inclusion s.le γ) = π (inclusion s.le γ))
    (σ : fixes j) : ρ (inclusion s.le σ) = π (inclusion s.le σ) := by
  obtain ⟨n, c⟩ := IsPGroup.iff_card.mp hg
  clear hg
  induction n generalizing G U with
  | zero =>
    have := (Nat.card_eq_one_iff_unique.mp (by simpa using c : Nat.card G = 1)).1
    exact Subsingleton.elim ..
  | succ n ih =>
    obtain ⟨Z, hz, hc⟩ := central c
    have : Z.Normal := ⟨fun z h g => by
      rw [mem_center_iff.mp (hz h) g, mul_inv_cancel_right]
      exact h⟩
    let Q := G ⧸ Z
    let q := QuotientGroup.mk' Z
    have sp : Nat.card G = p * Nat.card Q :=
      Z.card_eq_card_quotient_mul_card_subgroup.trans (by rw [hc, mul_comm])
    have cq := Nat.eq_of_mul_eq_mul_left hp.out.pos
      (sp.symm.trans (c.trans (pow_succ' ..)))
    have sm (a : ℕ) : ‖(a : K)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)
    rw [sp, Nat.cast_mul, norm_mul, mul_pow] at h
    obtain ⟨W, hw, hv⟩ := h.split (pow_pos (norm_pos_iff.mpr (NeZero.ne _)) _) (sm _) (sm _)
    let k := j.comp (clip hw.le).toRingHom
    have sw : Sees j k := ⟨_, rfl⟩
    have ek : k.comp (clip hv.le).toRingHom = i := by
      obtain ⟨l, e⟩ := s
      rw [← e]
      ext
      simp [k]
    have sv : Sees k i := ⟨_, ek⟩
    let inc := inclusion sv.le
    refine prime_step hw hj sw hγ (ρ.comp inc) (π.comp inc)
      (ht.restrict _ ek) (hu.restrict _ ek) hd Z hz hc (fun τ => ?_) σ
    rw [← div_eq_mul_inv]
    apply QuotientGroup.eq_iff_div_mem.mp
    exact ih hv (sw.inj hj) sv (hγ.mono sw) (q.comp ρ) (q.comp π)
      (ht.mono fun _ _ => congrArg q) (hu.mono fun _ _ => congrArg q)
      (congrArg q hd) τ cq

omit [IsAlgClosed Ω] in
lemma turn (hj : Injective j) {n : ℕ} [NeZero n] {x}
    (ex : x ^ n = j U.X) :
    ∃ χ : fixes j →* rootsOfUnity n Ω, Tracked χ ∧
      ∀ σ, ((χ σ).val : Ω) = σ.val x / x := by
  let χ : fixes j →* rootsOfUnity n Ω := {
    toFun σ := rootsOfUnity.mkOfPowEq _ (rot ex σ)
    map_one' := Subtype.ext (Units.ext (div_self (root_neq ex)))
    map_mul' σ τ := Subtype.ext (Units.ext (by
      change σ.val (τ.val x) / x = σ.val x / x * (τ.val x / x)
      rw [mul_comm, ← root_fixed hj (rot ex τ) σ, map_div₀, div_mul_div_cancel₀]
      exact ((map_ne_zero _).mpr (root_neq ex))))
  }
  have u : IsUnit (n : U.A) := by
    rw [← map_natCast (algebraMap K U.A)]
    exact (isUnit_iff_ne_zero.mpr (NeZero.ne _)).map _
  refine ⟨χ, (tracked_root U.X.isUnit u ex).mono ?_, fun _ => rfl⟩
  exact fun σ τ e => Subtype.ext (Units.ext (congrArg (· / x) e))

omit [Finite G] [IsAlgClosed Ω] in
lemma rotate {n} (c : Nat.card G = p ^ (n + 1))
    (ζ : rootsOfUnity (p ^ (n+1)) Ω) (hne : (ζ.val : Ω) ^ p ^ n ≠ 1) (g : G) :
    ∃ f : rootsOfUnity (p ^ (n+1)) Ω →* G, f ζ = g := by
  have order : orderOf ζ = p ^ (n + 1) := orderOf_eq_prime_pow (by
    intro eq
    apply hne
    rw [← rootsOfUnity.coe_pow, eq]
    rfl) (Subtype.ext ζ.property)
  have gen (x) : x ∈ zpowers ζ := by
    have top : zpowers ζ = ⊤ :=
      eq_top_of_card_eq _ ((zpowers ζ).card_le_card_group.antisymm (by
        rw [Nat.card_zpowers, order]; exact card_rootsOfUnity ..))
    rw [top]
    trivial
  have dvd : orderOf g ∣ orderOf ζ := by rw [order, ← c]; exact _root_.orderOf_dvd_natCard _
  exact ⟨monoidHomOfForallMemZpowers gen dvd, monoidHomOfForallMemZpowers_apply_gen gen dvd⟩

/-- On the inner band, any tracked monodromy into G is trivial as soon
as a #G-th root of the coordinate is fixed. -/
public theorem on_root (h : Inside U V (‖(Nat.card G : K)‖ ^ 2))
    (hg : IsPGroup p G)
    (hj : Injective j) (s : Sees j i)
    (ρ : fixes i →* G) (ht : Tracked ρ)
    {x} (ex : x ^ Nat.card G = j U.X)
    (σ : fixes j) (eq : σ.val x = x) : ρ (inclusion s.le σ) = 1 := by
  obtain ⟨_ | n, c⟩ := IsPGroup.iff_card.mp hg
  · rw [pow_zero] at c
    have := (Nat.card_eq_one_iff_unique.mp c).1
    exact Subsingleton.elim ..
  rw [c] at ex
  have ex' : x ^ p ^ (n + 1) = i V.X := by
    obtain ⟨l, e⟩ := s; simpa [← e] using ex
  obtain ⟨χ, tc, ec⟩ := turn (s.inj hj) ex'
  have ex0 : (x ^ p ^ n) ^ p = j U.X := by rw [← pow_mul, ← pow_succ, ex]
  obtain ⟨γ, ne⟩ := pilot_root hj ex0
  let inc := inclusion s.le
  obtain ⟨f, ef⟩ := rotate c (χ (inc γ)) (by
    rw [ec, div_pow, ← map_pow]
    exact mt (div_eq_one_iff_eq (root_neq ex0)).mp ne) (ρ (inc γ))
  have rigid := rigidity h hg hj s (γ := γ) ⟨_, ex0, ne⟩
    ρ (f.comp χ) ht (tc.mono fun _ _ => congrArg f) ef.symm σ
  have : χ (inclusion s.le σ) = 1 := Subtype.ext (Units.ext (by
    rw [ec]
    change σ.val x / x = 1
    rw [eq, div_self (root_neq ex)]))
  rw [rigid, MonoidHom.comp_apply, this, map_one]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Band
