module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Estimates

/-!
# Shortening relations and bounding radical denominators

For low-complexity parameters in a field of low degree over a rational function
field, no nontorsion member can be expressed in very small fractional powers:
see `Separation`. Here we give two consequences by simultaneous approximation
of the vector of exponents.

* Short relations, hence an effective basis theorem for the Kummer parameters.
* Small denominator for a radical in the field, needed for Galois openness.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

variable {I : Type} [Fintype I]

/-- Parameters in a field have good separation: if an element of the field is
(up to torsion) given by very small fractional powers, then it's torsion of small
order. -/
structure Separated (F : IntermediateField ℚ ℂ) (y : I → ℂ) (R : ℕ) : Prop where
  pos : 0 < R
  mem : ∀ i, y i ∈ F
  nz : ∀ i, y i ≠ 0
  tiny {x : ℂ} {n : ℕ} (hx : x ∈ F) (hn : 0 < n)
    (e : I → ℤ) (he : x ^ n = ∏ i, y i ^ e i) (hb : ∀ i, (e i).natAbs * R < n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ∧ x ^ t = 1

/-- Separation estimate. -/
def Separation : Prop :=
  ∀ m s : ℕ, ∃ C : ℕ, ∀ (H : ℕ) (A : Fin m → ℂ) (F : IntermediateField ℚ ℂ),
    2 ≤ H →
    AlgebraicIndependent ℚ A →
    IntermediateField.adjoin ℚ (Set.range A) ≤ F →
    (IntermediateField.adjoin ℚ (Set.range A)).relrank F ≤ H →
    ∀ {I : Type} [Fintype I], Fintype.card I ≤ s →
    ∀ y : I → ℂ, (∀ i, y i ∈ F) → (∀ i, y i ≠ 0) →
      (∀ i, PolynomialGap.SizedRoot A H (y i)) → Separated F y (H ^ C)

/-- Multiplicative independence in product notation. -/
def Free (y : I → ℂ) : Prop :=
  ∀ e : I → ℤ, ∏ i, y i ^ e i = 1 → e = 0

/-- Round after multiplying by an integer multiplier at most `R ^ #I`. -/
private theorem round_vec {n R : ℕ} (hn : 0 < n) (hR : 0 < R) (e : I → ℤ) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ Fintype.card I ∧ ∃ b : I → ℤ,
      ∀ i, (e i * t - b i * n).natAbs * R < n := by
  classical
  have : NeZero R := ⟨hR.ne'⟩
  let T := Fin (R ^ Fintype.card I + 1)
  let u (a : T) (i : I) : ℤ := e i * a.val * R
  let f (a : T) (i : I) : ZMod R := ↑(u a i / n)
  obtain ⟨a, a', ha, hf⟩ : ∃ a a' : T, a.val < a'.val ∧ f a = f a' := by
    obtain ⟨a, a', h, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [T])
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨a, a', h, hf⟩
    · exact ⟨a', a, h, hf.symm⟩
  choose b hb using fun i => Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff ..).mp (congrFun hf i))
  refine ⟨a'.val - a.val, Nat.sub_pos_of_lt ha, (Nat.sub_le ..).trans
    (Nat.le_of_lt_succ a'.isLt), b, fun i => ?_⟩
  rw [Nat.cast_sub ha.le]
  have eq : (e i * (a'.val - (a.val : ℤ)) - b i * n) * R =
      u a' i % n - u a i % n := by
    rw [Int.emod_def, Int.emod_def]
    unfold u at *
    linear_combination n * hb i
  suffices (u a' i % n - u a i % n).natAbs < n by
    rwa [← eq, Int.natAbs_mul, Int.natAbs_natCast] at this
  have nn : 0 < (n : ℤ) := by positivity
  have h1 (x : ℤ) := Int.emod_nonneg x nn.ne'
  have h2 (x : ℤ) := Int.emod_lt_of_pos x nn
  have := h1 (u a i)
  have := h1 (u a' i)
  have := h2 (u a i)
  have := h2 (u a' i)
  omega

variable {F : IntermediateField ℚ ℂ} {y : I → ℂ} {R : ℕ}

/-- Reduce relation data over denominator `n` to data over a controlled
denominator. -/
private theorem shorten (h : Separated F y R) {x : ℂ} (hx : x ∈ F)
    {n : ℕ} (hn : 0 < n) (e : I → ℤ) (he : x ^ n = ∏ i, y i ^ e i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ (Fintype.card I + 1) ∧
      ∃ b : I → ℤ, x ^ t = ∏ i, y i ^ b i ∧
        ∀ i, (e i * t - b i * n).natAbs < n := by
  obtain ⟨t, ht, ht', b, hb⟩ := round_vec hn h.pos e
  let z := ∏ i, y i ^ b i
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h.nz i)
  have hz : z ∈ F := prod_mem fun i _ => zpow_mem (h.mem i) _
  have eq : (x ^ t / z) ^ n = ∏ i, y i ^ (e i * t - b i * n) := by
    rw [div_pow, pow_right_comm, he]
    simp only [zpow_sub₀ (h.nz _), zpow_mul, zpow_natCast, Finset.prod_div_distrib,
      Finset.prod_pow, z]
  obtain ⟨r, hr, hr', eq'⟩ := h.tiny (F.div_mem (F.pow_mem hx t) hz) hn _ eq hb
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nz)] at eq'
  refine ⟨t * r, by positivity, by rw [pow_succ]; exact Nat.mul_le_mul ht' hr',
    fun i => b i * r, ?_, fun i => ?_⟩
  · simpa only [pow_mul, zpow_mul, zpow_natCast, Finset.prod_pow] using eq'
  · rw [Nat.cast_mul, ← mul_assoc, mul_right_comm (b i), ← sub_mul,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hr') (hb i)

/-- Denominator bound for extracting from a multiplicatively independent tuple. -/
theorem Separated.denominator (h : Separated F y R) (hf : Free y)
    {x : ℂ} (hx : x ∈ F) {n : ℕ} (hn : 0 < n) (e : I → ℕ)
    (he : x ^ n = ∏ i, y i ^ e i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ (Fintype.card I + 1) ∧ ∀ i, n ∣ e i * t := by
  obtain ⟨t, ht, ht', b, hb, -⟩ := shorten h hx hn (fun i => ↑(e i)) (by simpa using he)
  refine ⟨t, ht, ht', fun i => ?_⟩
  have eq : (fun i => ↑(e i) * (t : ℤ) - b i * n) = 0 := by
    apply hf
    simp only [zpow_sub₀ (h.nz _), zpow_mul, zpow_natCast, Finset.prod_div_distrib,
      Finset.prod_pow]
    have nz : ∏ i, y i ^ b i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      zpow_ne_zero _ (h.nz i)
    rw [← he, pow_right_comm, hb, div_self (pow_ne_zero _ nz)]
  have := sub_eq_zero.mp (congrFun eq i)
  rw [← Int.natCast_dvd_natCast, Nat.cast_mul, this]
  exact dvd_mul_left ..

/-- If there is a nontrivial relation there is a short one. -/
theorem Separated.short_relation (h : Separated F y R) (hf : ¬ Free y) :
    ∃ e : I → ℤ, ∏ i, y i ^ e i = 1 ∧ e ≠ 0 ∧
      ∀ i, (e i).natAbs ≤ R ^ (Fintype.card I + 1) := by
  unfold Free at hf
  push Not at hf
  obtain ⟨e, he, he'⟩ := hf
  obtain ⟨j, hj⟩ : ∃ i, e i ≠ 0 := not_forall.mp (fun h => he' (funext h))
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => (e i).natAbs)
    ⟨j, Finset.mem_univ _⟩
  let n := (e i).natAbs
  have hn : 0 < n := (Int.natAbs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  obtain ⟨t, ht, ht', b, hb, hb'⟩ := shorten h (one_mem F) hn e (by rw [he, one_pow])
  refine ⟨b, by rw [← hb, one_pow], ?_, fun k => le_trans ?_ ht'⟩
  · rintro rfl
    have := hb' i
    rw [Pi.zero_apply, zero_mul, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this.not_ge (Nat.le_mul_of_pos_right _ ht)
  · apply Nat.le_of_lt_succ
    apply lt_of_mul_lt_mul_right (a := n) _ hn.le
    have h := Int.natAbs_sub_le (e k * t) (e k * t - b k * n)
    rw [sub_sub_cancel, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast] at h
    refine lt_of_le_of_lt h ?_
    rw [Nat.succ_mul, mul_comm t]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (hi k (Finset.mem_univ _))) (hb' k)

/-- A multiplicatively independent subtuple whose division hull
contains all parameters, with bounded coefficients. -/
theorem exists_basis (h : ∀ J : Finset I, Separated F (fun i : J => y i) R) :
    ∃ J : Finset I, Free (fun i : J => y i) ∧
      ∀ i, ∃ d : ℕ, 0 < d ∧ d ≤ R ^ (Fintype.card I + 1) ∧
        ∃ e : J → ℤ, (∀ j, (e j).natAbs ≤ R ^ (Fintype.card I + 1)) ∧
          y i ^ d = ∏ j : J, y j ^ e j := by
  classical
  let B := Finset.univ.filter fun J : Finset I => Free (fun i : J => y i)
  have hb (J : Finset I) : J ∈ B ↔ Free (fun i : J => y i) := by simp [B]
  have h0 : ∅ ∈ B := (hb _).mpr fun _ _ => Subsingleton.elim _ _
  obtain ⟨J, hJ, hm⟩ := B.exists_max_image Finset.card ⟨_, h0⟩
  have hf := (hb _).mp hJ
  refine ⟨J, hf, fun i => ?_⟩
  by_cases hi : i ∈ J
  · have h1 : 1 ≤ R ^ (Fintype.card I + 1) := Nat.one_le_pow _ _ (h J).pos
    refine ⟨1, Nat.one_pos, h1, fun j => if j = ⟨i, hi⟩ then 1 else 0, fun j => ?_, ?_⟩
    · beta_reduce
      split
      · exact h1
      · exact Nat.zero_le _
    · simp [apply_ite]
  · let K := insert i J
    have hk : ¬ Free (fun j : K => y j) := fun h' =>
      have hlt : J.card < K.card := by simp [K, hi]
      hlt.not_ge (hm K ((hb _).mpr h'))
    obtain ⟨e, he, he0, he'⟩ := (h K).short_relation hk
    have he'' (j : K) : (e j).natAbs ≤ R ^ (Fintype.card I + 1) :=
      (he' j).trans (Nat.pow_le_pow_right (h K).pos
        (Nat.succ_le_succ (Fintype.card_subtype_le _)))
    let a : K := ⟨i, Finset.mem_insert_self ..⟩
    let f (j : J) : K := ⟨j, Finset.mem_insert_of_mem j.property⟩
    have ha : a ∉ J.attach.image f := by
      intro ha
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha
      have : j.val = i := congrArg Subtype.val hj
      exact hi (this ▸ j.property)
    have hf' : Function.Injective f :=
      fun _ _ hj => Subtype.ext (congrArg (fun j : K => j.val) hj)
    rw [Finset.univ_eq_attach, show K.attach = insert a (J.attach.image f)
      from J.attach_insert i, Finset.prod_insert ha, Finset.prod_image hf'.injOn,
      ← Finset.univ_eq_attach] at he
    change y i ^ e a * ∏ j : J, y j ^ e (f j) = 1 at he
    have nea : e a ≠ 0 := by
      intro h0
      rw [h0, zpow_zero, one_mul] at he
      apply he0
      funext j
      rcases Finset.mem_insert.mp j.property with h | h
      · rw [show j = a from Subtype.ext h]
        exact h0
      · exact congrFun (hf (fun j => e (f j)) he) ⟨j, h⟩
    refine ⟨(e a).natAbs, Int.natAbs_pos.mpr nea, he'' _, ?_⟩
    rcases nea.lt_or_gt with h | h
    · refine ⟨fun j => e (f j), fun j => he'' _, ?_⟩
      rw [← zpow_natCast, Int.natCast_natAbs, abs_of_neg h, zpow_neg]
      exact (eq_inv_of_mul_eq_one_right he).symm
    · refine ⟨fun j => -e (f j), ?_, ?_⟩
      · simpa only [Int.natAbs_neg] using fun j => he'' (f j)
      · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_pos h]
        simp only [zpow_neg, Finset.prod_inv_distrib]
        exact eq_inv_of_mul_eq_one_left he

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
