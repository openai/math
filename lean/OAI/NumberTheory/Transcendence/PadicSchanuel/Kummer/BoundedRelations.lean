module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Root
import OAI.NumberTheory.Transcendence.Fields.Automorphism
-- For the private Kummer and character helpers.
import all OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer

open OAI.NumberTheory.Transcendence.Schanuel IntermediateField

variable {L : ℕ}

section Descent

open OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer Orbit

variable {ι : Type} [Fintype ι] {a : ι → ℂ}
variable {F : IntermediateField ℚ ℂ} {R : ℕ}

theorem small_gcd (hL : Nat.Prime L) {t b : ℕ} (ht : 0 < t) (hle : t ≤ L ^ b) (n : ℕ) :
    t.gcd (L ^ n) ∣ L ^ b := by
  obtain ⟨j, -, eq⟩ := (Nat.dvd_prime_pow hL).mp (Nat.gcd_dvd_right t (L ^ n))
  rw [eq]
  apply pow_dvd_pow
  rw [← Nat.pow_le_pow_iff_right hL.one_lt, ← eq]
  exact (Nat.le_of_dvd ht (Nat.gcd_dvd_left ..)).trans hle

lemma pow_invariant {n : ℕ} {x : ℂ} (hx : x ^ n ∈ F) (σ : Gal(ℂ/F)) :
    σ x ^ n = x ^ n := by
  rw [← map_pow]
  exact σ.commutes ⟨_, hx⟩

/-- Descent for powers in the abelian extension. -/
lemma descend {n B : ℕ} {σ : Gal(ℂ/F)}
    (hσ : ∀ z : ℂ, z ^ n = 1 → σ z = z ^ (B + 1))
    {y : ℂ} (hy : y ≠ 0) (hyn : y ^ n ∈ F)
    (h : ∀ τ : rootFix F ℂ, τ.val y = y) :
    ∃ x ∈ F, x ^ n = (y ^ n) ^ B := by
  refine ⟨y ^ (B + 1) / σ y, (Fields.fixed_iff_mem F _).mp ?_, ?_⟩
  · intro τ
    have hroot : (τ y / y) ^ n = 1 := by
      rw [div_pow, pow_invariant hyn, div_self (pow_ne_zero _ hy)]
    have he := hσ _ hroot
    rw [map_div₀, div_pow, div_eq_div_iff (by simp [hy]) (by simp [hy])] at he
    rw [map_div₀, map_pow, rootFix_commute ℂ y h σ τ,
      div_eq_div_iff (by simp [hy]) (by simp [hy]), ← he]
    exact mul_comm _ _
  · rw [div_pow, pow_right_comm y, pow_invariant hyn, pow_succ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

lemma expChar {n : ℕ} (hn : 0 < n) (σ : Gal(ℂ/F)) :
    ∃ B : ℕ, ∀ z : ℂ, z ^ n = 1 → σ z = z ^ (B + 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one
    (show σ ζ ^ n = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨m + n - 1, fun z hz => ?_⟩
  rw [Nat.sub_add_cancel (by omega), pow_add, hz, mul_one]
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hm, pow_right_comm]

/-- Pure Kummer shifts, obtained by duality. -/
theorem pure_shift (hL : Nat.Prime L) (sep : Separated F a R) (hi : Free a) {N s : ℕ}
    (hs : R ^ (Fintype.card ι + 1) ≤ L ^ s) :
    let D := L ^ s
    let n := L ^ N
    ∀ b : ι → ℂ, (∀ i, b i ^ n = a i) →
      ∀ y : ι → ℂ, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(ℂ/F), (∀ i, σ (b i) = b i * y i ^ (D * D)) ∧
          (∀ m : ℕ, 0 < m → ∀ z : ℂ, z ^ m = 1 → σ z = z) := by
  intro D n b hb y hy
  have hn : 0 < n := pow_pos hL.pos _
  have ha := sep.nz
  let a' (i : ι) : F := ⟨_, sep.mem i⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom ℂ a' b hb0 hb
  let v : ι → rootsOfUnity n ℂ := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ (D * D) ∈ κ.range by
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
  -- Descend for every automorphism: n ∣ B * e i * D for every
  -- B as obtained below. Thus raising y i to e i * D returns to
  -- F, and one more D kills this torsion.
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, pow_right_comm, pow_mul, ← pow_mul _ (e i)]
  let ξ := y i ^ (e i * D)
  change ξ ^ D = 1
  have hξ : ξ ^ n = 1 := by unfold ξ; rw [pow_right_comm, hy, one_pow]
  have hξF : ξ ∈ F := by
    apply (Fields.fixed_iff_mem F _).mp
    intro σ
    obtain ⟨B, hc⟩ := expChar hn σ
    obtain ⟨x, hx, hx'⟩ := descend hc hu hum fixed
    have hx'' : x ^ n = ∏ i, a i ^ (e i * B) := by
      simp only [pow_mul, Finset.prod_pow]
      rw [← hun]
      exact hx'
    obtain ⟨t, ht, ht', hden⟩ := sep.denominator hi hx hn _ hx''
    obtain ⟨k, hk⟩ : n ∣ e i * B * D := by
      apply dvd_trans _ (mul_dvd_mul_left _ (small_gcd hL ht (ht'.trans hs) N))
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (hden i) (dvd_mul_left ..)
    rw [hc ξ hξ, pow_succ]
    have : ξ ^ B = 1 := by
      unfold ξ
      rw [← pow_mul, mul_right_comm (e i), hk, pow_mul, hy, one_pow]
    rw [this, one_mul]
  obtain ⟨t, ht, ht', he⟩ := sep.tiny hξF hn 0 (by simp [hξ]) (by simp [hn])
  have hR : R ≤ R ^ (Fintype.card ι + 1) := Nat.le_self_pow (by simp) _
  rw [← orderOf_dvd_iff_pow_eq_one]
  apply dvd_trans _ (small_gcd hL ht (ht'.trans (hR.trans hs)) N)
  exact orderOf_dvd_iff_pow_eq_one.mpr (pow_gcd_eq_one.mpr ⟨he, hξ⟩)

end Descent

public lemma add_alg {K : Type} [Field K] [Algebra ℚ K] (F : IntermediateField ℚ K)
    {t : K} (ht : IsAlgebraic ℚ t) :
    ∃ E : IntermediateField ℚ K, F ≤ E ∧ t ∈ E ∧ F.relrank E ≤ (minpoly ℚ t).natDegree := by
  have h : F ≤ F⟮t⟯.restrictScalars ℚ :=
    fun _ hx => F⟮t⟯.algebraMap_mem ⟨_, hx⟩
  refine ⟨_, h, mem_adjoin_simple_self F t, ?_⟩
  rw [relrank_eq_rank_of_le h]
  have hi : IsIntegral F t := ht.isIntegral.tower_top
  have := adjoin.finiteDimensional hi
  change Module.rank F F⟮t⟯ ≤ _
  rw [← Module.finrank_eq_rank, adjoin.finrank hi]
  apply Nat.cast_le.mpr
  have hM := minpoly.monic ht.isIntegral
  rw [← hM.natDegree_map (algebraMap ℚ F)]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ..) (hM.map _).ne_zero

section Chart
variable {ι : Type} [Fintype ι] {n : ℕ}

lemma row_of_relation {J : Finset (Fin n)} (y : Fin n → ℂ) (hy : ∀ j, y j ≠ 0)
    {i : Fin n} (hi : i ∉ J) {d N : ℕ} (hd : 0 < d) (hd' : d ≤ N)
    (e : J → ℤ) (he : ∀ j, (e j).natAbs ≤ N)
    (h : y i ^ d = ∏ j : J, y j ^ e j) :
    ∃ r : Fin n → ℤ, (∀ j, (r j).natAbs ≤ N) ∧ r i ≠ 0 ∧
      (∀ j ∉ J, j ≠ i → r j = 0) ∧ ∏ j, y j ^ r j = 1 := by
  let g (j : Fin n) := if h : j ∈ J then e ⟨j, h⟩ else 0
  refine ⟨fun j => (if j = i then (d : ℤ) else 0) - g j, fun j => ?_, ?_, ?_, ?_⟩
  · by_cases hji : j = i
    · simpa [g, hji, hi] using hd'
    by_cases hj : j ∈ J
    · simpa [g, hji, hj] using he ⟨j, hj⟩
    simp [g, hji, hj]
  · simp [g, hi, hd.ne']
  · intro j hj hji
    simp [g, hj, hji]
  · have eq : ∏ j, y j ^ g j = y i ^ d := by
      simp only [g, apply_dite, Fintype.prod_dite, zpow_zero,
        Finset.prod_const_one, mul_one, h]
      apply Finset.prod_congr (by ext; simp)
      intros; rfl
    simp only [zpow_sub₀ (hy _), Finset.prod_div_distrib, eq]
    simp [apply_ite, hy]

@[expose] public section

/-- Multiplicatively independent coordinates of `y` indexed by `J`, with bounded
multiplicative relations for the other coordinates. For every radical order
`L^N`, Galois shifts of the selected roots in steps of size `u` fix the tuple `b`
and the marker `t`. -/
structure Chart (b : ι → ℂ) (y : Fin n → ℂ) (t : ℂ)
    (L u B : ℕ) (J : Finset (Fin n)) : Prop where
  nonempty : J.Nonempty
  pos : 0 < u
  le : u ≤ B
  row : ∀ i ∉ J, ∃ r : Fin n → ℤ,
    (∀ j, (r j).natAbs ≤ B) ∧ r i ≠ 0 ∧
      (∀ j ∉ J, j ≠ i → r j = 0) ∧ ∏ j, y j ^ r j = 1
  shift (N : ℕ) {ζ : ℂ} (hζ : ζ ^ (L ^ N) = 1)
      (z : J → ℂ) (hz : ∀ j, z j ^ (L ^ N) = y j) (α : J → ℕ) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (b i) = b i) ∧ σ t = t ∧ σ ζ = ζ ∧
      ∀ j, σ (z j) = z j * ζ ^ (u * α j)

/-- One explicit polynomial bound. -/
def cost (s n L C D H : ℕ) : ℕ :=
  (((2 + H + H ^ s * D) ^ C) ^ (n + 1) * L) ^ 2

/-- Bounded multiplicative relations and Galois shifts for a tuple of bounded
algebraic complexity over a rational function field. A transcendental coordinate
ensures that the pivot set is nonempty. -/
theorem exists_chart (sep : Orbit.Separation)
    {m : ℕ} (A : Fin m → ℂ) (hA : AlgebraicIndependent ℚ A)
    {t : ℂ} (ht : IsAlgebraic ℚ t)
    (a : Fin n → ι) (hL : L.Prime) :
    ∃ C D : ℕ, ∀ H : ℕ, ∀ b : ι → ℂ, (∀ i, PolynomialGap.SizedRoot A H (b i)) →
      (∀ j, b (a j) ≠ 0) → (∃ j, Transcendental ℚ (b (a j))) →
      ∃ u J, Chart b (b ∘ a) t L u (cost (Fintype.card ι) n L C D H) J := by
  obtain ⟨C, hC⟩ := sep m n
  let D := (minpoly ℚ t).natDegree
  refine ⟨C, D, ?_⟩
  rintro H b hroot hnz ⟨i, hi⟩
  let K := adjoin ℚ (Set.range A)
  let K' := adjoin ℚ (Set.range A ∪ Set.range b)
  have hK : K ≤ K' := adjoin.mono _ _ _ Set.subset_union_left
  obtain ⟨F, hF, htF, hr⟩ := add_alg K' ht
  have hb (j) : b j ∈ F := hF (subset_adjoin _ _ (Or.inr ⟨j, rfl⟩))
  let H' := 2 + H + H ^ Fintype.card ι * D
  let R := H' ^ C
  let B := cost (Fintype.card ι) n L C D H
  have hr' : K.relrank F ≤ H' := by
    rw [← relrank_mul_relrank hK hF]
    refine (mul_le_mul' (PolynomialGap.root_relrank b hroot hA) hr).trans ?_
    have h : H ^ Fintype.card ι * D ≤ H' := Nat.le_add_left ..
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_le.mpr h
  have hsep (J : Finset (Fin n)) : Orbit.Separated F (fun j : J => b (a j)) R :=
    hC H' A F (by unfold H'; omega) hA (hK.trans hF) hr'
      (by simpa using Fintype.card_subtype_le (fun j => j ∈ J))
      _ (fun _ => hb _) (fun _ => hnz _)
      fun _ => (hroot _).mono (by unfold H'; omega)
  obtain ⟨J, hfree, hJ⟩ := Orbit.exists_basis (y := b ∘ a) hsep
  rw [Fintype.card_fin] at hJ
  have hR := (hsep J).pos
  let Q := R ^ (n + 1)
  have hQ : 1 ≤ Q := pow_pos hR _
  obtain ⟨s, hs, hs'⟩ := exists_nat_pow_near hQ hL.one_lt
  let T := L ^ (s + 1)
  have hT : 0 < T := pow_pos hL.pos _
  have hle : T * T ≤ B := by
    change T * T ≤ (Q * L) ^ 2
    rw [← sq]
    exact Nat.pow_le_pow_left (by unfold T; rw [pow_succ]; gcongr) _
  have hQB : Q ≤ B := hs'.le.trans ((Nat.le_mul_of_pos_right _ hT).trans hle)
  refine ⟨T * T, J, ?_, mul_pos hT hT, hle, ?_, ?_⟩
  · by_contra he
    have : IsEmpty (↥J) := ⟨fun j => he ⟨j, j.property⟩⟩
    obtain ⟨d, hd, -, _, -, he⟩ := hJ i
    rw [Fintype.prod_empty] at he
    apply hi.pow hd
    change IsAlgebraic ℚ ((b ∘ a) i ^ d)
    rw [he]
    exact isAlgebraic_one
  · intro j hj
    obtain ⟨d, hd, hd', e, he, he'⟩ := hJ j
    exact row_of_relation _ hnz hj hd (hd'.trans hQB) e (fun _ => (he _).trans hQB) he'
  · intro N ζ hζ z hz α
    have hc : R ^ (Fintype.card (↥J) + 1) ≤ T := by
      refine le_trans ?_ hs'.le
      apply Nat.pow_le_pow_right hR
      exact Nat.succ_le_succ (by simpa using Fintype.card_subtype_le (fun j => j ∈ J))
    obtain ⟨σ, hσ, hfix⟩ := pure_shift (N := N) hL (hsep J) hfree hc z hz
      (fun j => ζ ^ (α j)) (fun _ => by rw [pow_right_comm, hζ, one_pow])
    refine ⟨σ.restrictScalars ℚ, fun j => σ.commutes ⟨_, hb j⟩,
      σ.commutes ⟨_, htF⟩, hfix _ (pow_pos hL.pos _) _ hζ, fun j => ?_⟩
    rw [mul_comm _ (α j), pow_mul]
    exact hσ j

end

end Chart
end OAI.NumberTheory.Transcendence.PadicSchanuel.Kummer
