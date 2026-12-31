module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Claim
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.TruncatedValuationCardinality

/-! # Application dictionary for manuscript's ring version -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real

namespace Scalar
variable (K : GField)

def over (q : Nat.Primes) : FinPlace K :=
  (FinPlace.p_surjective q).choose

theorem p_over (q : Nat.Primes) : (over K q).p = q :=
  (FinPlace.p_surjective q).choose_spec

def F (q : Nat.Primes) : K.G := (over K q).arFrob ℚ

variable {K} {R : Type}

theorem at_F {c : K.G → R} (hc : ∀ x y, IsConj x y → c x = c y) (v : FinPlace K) :
    c (v.arFrob ℚ) = c (F K v.p) := by
  apply hc
  apply FinPlace.isConj_arFrob
  rw [FinPlace.restrict_rat, FinPlace.restrict_rat, p_over]

variable [CommRing R] [Finite R] {r : ℕ} (t n m δ : ℝ)
  (c : K.G → R) (A B : K.G → Fin r → R) (ψ : R →+ UnitAddCircle)

def trial : Trial where
  t := t
  n := n
  m := m
  δ := δ
  K := K
  Y := Fin r → R
  b := B
  χ h :=
    { toFun := fun y => ψ (∑ k, A h k * y k)
      map_zero' := by simp
      map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib] }
  phase q := ψ (c (F K q))


theorem valid (S : Finset Nat.Primes) (D : ℝ)
    (hu : ∀ v : FinPlace K, v.p ∉ S → v.ramIdx ℚ = 1)
    (hc : ∀ x y, IsConj x y → c x = c y)
    (hf : ∀ h g, c (h * g⁻¹) = ∑ k, A h k * B g k)
    (hs : r * log (Nat.card R) ≤ D * n) (hl : m/n ≤ D) (hδ : 0 < δ) :
    (trial t n m δ c A B ψ).Valid S D where
  unram := hu
  factor v _ g := by
    change FinPlace K at v
    change K.G at g
    change ψ (∑ k, A (v.arFrob ℚ * g) k * B g k) = ψ (c (F K v.p))
    rw [← hf, mul_inv_cancel_right, at_F hc v]
  size := by
    change log (Nat.card (Fin r → R)) ≤ D * n
    rwa [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]
  lam := hl
  pos := hδ

/-- Size input for either choice of modulus (or any nonzero fixed base). -/
theorem size {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (x : integers L) (hx : x ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ, Finite (integers L ⧸ Ideal.span {x^n}) ∧
      log (Nat.card (integers L ⧸ Ideal.span {x^n})) = C * n := by
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx
  have hn : 0 ≤ ordInt (x : L) := WithTop.coe_le_coe.mp (by
    rw [coe_ordInt hx']
    exact mem_integers_iff.mp x.property)
  let e := (ordInt (x : L)).toNat
  have hxv : ord L x = e := by rw [← coe_ordInt hx']; exact_mod_cast (Int.toNat_of_nonneg hn).symm
  refine ⟨e * log (resCard L), fun n => ?_⟩
  have hv : ord L (x ^ n : integers L) = (n * e : ℕ) := by
    change ord L ((x : L) ^ n) = _
    rw [AddValuation.map_pow, hxv]
    exact (map_nsmul (Nat.castAddMonoidHom (WithTop ℤ)) n e).symm
  rw [integers.span_singleton_eq hv, integers.card_quotient_pow, Nat.cast_pow, log_pow,
    Nat.cast_mul]
  exact ⟨integers.finite_quotient_pow .., by ring⟩

end Scalar
end OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation
