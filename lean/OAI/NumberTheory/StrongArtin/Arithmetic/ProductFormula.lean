module

public import OAI.NumberTheory.StrongArtin.Arithmetic.Place

/-! # The product formula

For our concrete places, deduce this immediately from the case of ℚ by
compatibility of norms. This keeps the adelic theory independent of the
bridge to mathlib's model of places. See also
Mathlib.NumberTheory.NumberField.ProductFormula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Filter
open scoped Classical

namespace OAI.NumberTheory.StrongArtin

private def qnorm (x : ℚ) (p : Spot) := ‖algebraMap ℚ p.base x‖


private theorem qnorm_prime (p : ℕ) (hp : p.Prime) :
    HasProd (qnorm p) 1 := by
  let v : Spot := .fin ⟨p,hp⟩
  have hpv : qnorm p v = (p : ℝ)⁻¹ := by
    unfold qnorm
    rw [map_natCast]
    exact @Padic.norm_p _ ⟨hp⟩
  have hpi : qnorm p .inf = p := by
    unfold qnorm
    rw [map_natCast]
    exact Real.norm_natCast _
  have h : ∏ s ∈ ({.inf,v} : Finset Spot), qnorm p s = 1 := by
    rw [Finset.prod_pair (by simp [v]), hpv, hpi, mul_inv_cancel₀]
    exact_mod_cast hp.ne_zero
  rw [← h]
  apply hasProd_prod_of_ne_finset_one
  rintro (q|_) hq
  · unfold qnorm
    rw [map_natCast]
    exact (@Padic.norm_natCast_eq_one_iff q.val _ p).mpr <|
      (Nat.coprime_primes q.prop hp).mpr fun e =>
        hq (by rw [show q = ⟨p,hp⟩ from Subtype.ext e]; simp [v])
  · simp at hq

private theorem qnorm_nat (n : ℕ) (hn : n ≠ 0) :
    HasProd (qnorm n) 1 := by
  unfold qnorm
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p hp => exact qnorm_prime p hp
  | mul a b ha hb =>
    simpa [qnorm, norm_mul] using
      (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))


private theorem qnorm_int (n : ℤ) (hn : n ≠ 0) :
    HasProd (qnorm n) 1 := by
  cases n with
  | ofNat n => simpa using qnorm_nat n (fun h => hn (by rw [h]; rfl))
  | negSucc n =>
    rw [show qnorm ((Int.negSucc n : ℤ) : ℚ) = qnorm ((n+1 : ℕ) : ℚ) by
      ext; simp [qnorm]; rw [← neg_add_rev, norm_neg]]
    exact qnorm_nat _ (Nat.succ_ne_zero _)

private theorem qnorm_unique {x : ℚ} (hx : x ≠ 0) {c : ℝ}
    (h : HasProd (qnorm x) c) : c = 1 := by
  have hm := h.mul (qnorm_nat x.den x.den_ne_zero)
  have he : x * x.den = x.num := by
    exact (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den |>.symm
  apply HasProd.unique _ (qnorm_int x.num (by simpa))
  rw [← he]
  unfold qnorm
  simpa only [map_mul, norm_mul, qnorm, mul_one] using hm


variable {K : NF}

/-- An eventually statement on finite places suffices on all places. -/
theorem Places.eventually_of_finite {P : Places K → Prop}
    (h : ∀ᶠ v : FinitePlaces K in cofinite, P v.place) :
    ∀ᶠ v in cofinite, P v := by
  have hbad : Set.Finite {v : FinitePlaces K | ¬P v.place} := h
  apply ((hbad.image FinitePlaces.place).union
    (Set.finite_range (fun v : Place K .inf => (⟨_,v⟩ : Places K)))).subset
  rintro ⟨p,v⟩ hv
  cases p
  · exact Or.inl ⟨⟨_,v⟩, hv, rfl⟩
  · exact Or.inr ⟨v,rfl⟩

theorem NF.eventually_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Places K in cofinite, v.abs x = 1 :=
  Places.eventually_of_finite ((NF.eventually_unit hx).mono fun v h => by
    change v.2.loc.abs (v.emb x) = 1
    rw [Local.abs_eq, h, one_pow])


theorem Local.norm_absNorm {p : Spot} (F : Local p) (x : F) :
    ‖Algebra.norm p.base x‖ = F.abs x := by
  rw [← norm_algebraMap' p.bar, Algebra.norm_eq_prod_embeddings, norm_prod]
  simp_rw [norm_map]
  rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
  rfl

theorem NF.product_formula {x : K} (hx : x ≠ 0) :
    HasProd (fun v : Places K => v.abs x) 1 := by
  obtain ⟨c,h⟩ : Multipliable (fun v : Places K => v.abs x) :=
    multipliable_of_hasFiniteMulSupport (NF.eventually_abs_eq_one hx)
  have hc : c = 1 := by
    apply qnorm_unique (x := Algebra.norm ℚ x)
    · exact mt Algebra.norm_eq_zero_iff.mp hx
    apply h.sigma
    intro p
    rw [qnorm, Place.absNorm, norm_prod]
    simp_rw [Local.norm_absNorm]
    exact hasProd_fintype _
  exact hc ▸ h

end OAI.NumberTheory.StrongArtin
