module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.DegreeFiltration
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Increments
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import OAI.NumberTheory.ABC.Witt.Eval

/-!
# Taylor coefficient charge estimate (internal calculation)

We work with functions on an infinitesimal disk, i.e., truncated
polynomials with a charge bound that is allowed to grow linearly in
the truncation variable. Contraction by [Z] (Teichmüller of that
variable) can pay Witt charge. This will let us safely solve implicit
problems without a dependence on truncation order.

The estimate derives a charge bound for a Taylor coefficient of the
pilot, assuming bounds satisfied by the inputs and the certificate
identity on the disk.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Polynomial OAI.NumberTheory.ABC.Witt

/-- Truncated polynomial ring. -/
public def Disk (R : Type) [CommRing R] (P : ℕ) : Type :=
  R[X] ⧸ Ideal.span ({X^P} : Set R[X])

public section
variable {k R : Type} [CommRing k] [CommRing R] {P : ℕ}

namespace Disk

@[no_expose] instance : CommRing (Disk R P) := by unfold Disk; infer_instance

def mk : R[X] →+* Disk R P := Ideal.Quotient.mk _

def embed : R →+* Disk R P := mk.comp C

-- Scoped to the disk calculation; don't rely on definitional compatibility
-- with other actions (e.g. of ℤ).
@[no_expose] scoped instance [Algebra k R] : Algebra k (Disk R P) :=
  (embed.comp (algebraMap k R)).toAlgebra

lemma scalars [Algebra k R] (x : k) :
    embed (algebraMap k R x) = algebraMap k (Disk R P) x := by exact Eq.refl _

/-- Translation parameter. -/
def Z : Disk R P := mk X

lemma nil : (Z : Disk R P) ^ P = 0 := by
  rw [Z, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma coeff_mk {f g : R[X]} (h : (mk f : Disk R P) = mk g)
    {i : ℕ} (hi : i < P) : f.coeff i = g.coeff i := by
  have := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  exact sub_eq_zero.mp (by simpa using X_pow_dvd_iff.mp this i hi)

/-- Disk filtration, with slope `a`. -/
def charge (c : Charge R) (a P : ℕ) : Charge (Disk R P) where
  ok d x := ∃ f, mk f = x ∧ (c.poly a).ok d f
  mono' := by
    rintro _ _ _ ⟨f, rfl, hf⟩ h
    exact ⟨_, rfl, hf.mono h⟩
  add' := by
    rintro _ _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨_, map_add _ _ _, hf.add hg⟩
  zero' := ⟨_, map_zero _, (c.poly a).zero⟩
  neg' := by
    rintro _ _ ⟨f, rfl, hf⟩
    exact ⟨_, map_neg _ _, hf.neg⟩
  one' := ⟨_, map_one _, (c.poly a).one⟩
  mul' := by
    rintro _ _ _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨_, map_mul _ _ _, hf.mul hg⟩

variable {c c' : Charge R} {a a' n : ℕ}

lemma charge_mono (h : ∀ d x, c.ok d x → c'.ok d x) (ha : a ≤ a')
    {x : Disk R P} (hx : (charge c a P).ok n x) :
    (charge c' a' P).ok n x := by
  obtain ⟨f, hf, ok⟩ := hx
  exact ⟨f, hf, fun i => (h _ _ (ok i)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right i ha) _)⟩

lemma ok_embed {x : R} (hx : c.ok n x) : (charge c a P).ok n (embed x) :=
  ⟨C x, rfl, hx.poly_C⟩

lemma ok_coeff {f : R[X]} (hf : (charge c a P).ok n (mk f)) {i : ℕ} (hi : i < P) :
    c.ok (n + a * i) (f.coeff i) := by
  obtain ⟨g, hg, ok⟩ := hf
  rw [← coeff_mk hg hi]
  exact ok i

lemma lowers {x : Disk R P} (hx : (charge c a P).ok (a * n) x) :
    (charge c a P).ok 0 (Z^n * x) := by
  obtain ⟨f, rfl, hf⟩ := hx
  refine ⟨X^n * f, by rw [map_mul, map_pow, Z], fun i => ?_⟩
  rw [coeff_X_pow_mul']
  split
  · next hi =>
    simpa only [← Nat.mul_add, Nat.add_sub_of_le hi, Nat.zero_add] using hf (i-n)
  · exact c.zero

variable {p s : ℕ} [Fact p.Prime]

lemma pays {x : W p s (Disk R P)} (hx : ((charge c a P).w p s).ok a x) :
    ((charge c a P).w p s).ok 0 (W.teich Z * x) := by
  intro j
  rw [Nat.zero_mul, W.slot_teich_mul]
  exact lowers (hx j)

lemma nil_teich : (W.teich Z : W p s (Disk R P)) ^ P = 0 := by
  rw [← map_pow, nil, map_zero]

lemma ok_Z : (charge c a P).ok 0 Z := by
  simpa only [pow_one, mul_one] using lowers (n := 1) ((charge c a P).one.mono (Nat.zero_le _))

variable [Algebra k R] {I : Type}

/-! ## Cancellation of the low-degree denominator cost -/

private lemma clearing {r : R} (hr : c.ok a r) (x : I → R)
    (w v : I → ℕ) (Q : MvPolynomial I k)
    (hc : ∀ y : k, c.ok 0 (algebraMap k R y))
    (hx : ∀ i, c.ok (a * (w i + v i)) (r ^ w i * x i))
    {H K : ℕ} (h : ∀ d ∈ Q.support, Finsupp.weight w d ≤ H ∧ Finsupp.weight v d ≤ K) :
    c.ok (a * (H + K)) (r ^ H * MvPolynomial.aeval x Q) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Charge.sum fun d hd => ?_
  obtain ⟨hw, hv⟩ := h d hd
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
  have cleq : r ^ Finsupp.weight w d * ∏ i ∈ d.support, x i ^ d i =
      ∏ i ∈ d.support, (r ^ w i * x i) ^ d i := by
    simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
  rw [mul_left_comm, hl, pow_add, mul_comm _ (r^l), mul_assoc (r^l), cleq]
  refine ((hc _).mul ((hr.pow l).mul (Charge.prod (fun i _ => (hx i).pow (d i))))).mono ?_
  rw [zero_add]
  have sum : ∑ i ∈ d.support, a * (w i + v i) * d i =
      a * (Finsupp.weight w d + Finsupp.weight v d) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [sum, ← Nat.mul_add]
  exact Nat.mul_le_mul_left a (by omega)

/-! ## Taylor coefficient -/

/-- Represent a shifted pilot evaluation by a polynomial
with known coefficients. -/
private lemma Taylor (r : R) (t : I → W p s R) (F : WP I s k) (δ : I → W p s k) :
    ∃ g : R[X],
      (mk g : Disk R P) = waeval (fun i => W.map embed (t i) +
        W.teich (Z * embed r) * W.map (algebraMap k _) (δ i)) F ∧
      ∀ e, g.coeff e = r^e * waeval t ((move F δ).coeff e) := by
  rw [← eval₂_move]
  let f : R →ₐ[k] Disk R P := { embed with commutes' := scalars }
  generalize move F δ = f'
  induction f' using Polynomial.induction_on' with
  | add _ _ ih jh =>
    obtain ⟨g, hg, cg⟩ := ih
    obtain ⟨h, hh, ch⟩ := jh
    exact ⟨g + h, by rw [map_add, hg, hh, eval₂_add], fun e =>
      by rw [coeff_add, coeff_add, map_add, mul_add, cg, ch]⟩
  | monomial n y =>
    refine ⟨monomial n (r^n * waeval t y), ?_, fun e => ?_⟩
    · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eval₂_monomial]
      change f _ * Z ^ n = waeval (fun i => W.map f (t i)) y * (Z * f r) ^ n
      rw [map_mul, map_pow, algHom_waeval, mul_pow]
      ac_rfl
    · rw [coeff_monomial, coeff_monomial]
      split
      · subst e; rfl
      · rw [map_zero, mul_zero]

variable [NeZero s]

/-- The internal estimate.

The certificate's data is the pilot F, its expression Q, and degree
bounds. P is the scale at this characteristic. We'll use the `e`-th
Taylor coefficient, for some e < P, in direction δ.

On the disk, we have the translated identity with Witt inputs:
t' shifted pilot coordinates, y base inputs, g log inputs, J Jacobian.
b is the charge-clearing Witt vector. u adjusts the Jacobian for
the shift. r and j are respective base terms of b and the adjusted
Jacobian; they don't involve the disk variable.

Charge hypotheses are that u, b, the b-cleared y inputs and the g
inputs have bounded charge. The conclusion is charge O(P) for the
Taylor coefficient, after the Jacobian power and allowance for losses. -/
theorem estimate {S : Type} {E q L K e : ℕ}
    (hL : 0 < L) (hq : 2 * E ≤ q) (he : e < P)
    (hc : ∀ x : k, c.ok 0 (algebraMap k R x))
    {F : WP I s k} {δ : I → W p s k}
    {Q : MvPolynomial (S ⊕ I × Fin s) k}
    (cost : ∀ d ∈ Q.support,
      (L*2) * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ L*q * P ∧
      Finsupp.weight (Sum.elim (fun _ => 0) (fun i => p ^ i.2.val)) d ≤ K*P)
    {r j : R} {t : I → W p s R}
    {b u J : W p s (Disk R P)} {t' : I → W p s (Disk R P)}
    {y : S → W p s (Disk R P)} {g : I → W p s (Disk R P)}
    (hr : W.base b = embed r) (hj : W.base (u * J) = embed j)
    (ht : ∀ i, t' i = W.map embed (t i) + W.teich Z * W.teich (W.base b)^E *
      W.map (algebraMap k _) (δ i))
    (hb : ((charge c a P).w p s).ok a b)
    (hu : ((charge c a P).w p s).ok a u)
    (hy : ∀ i, ((charge c a P).w p s).ok a (b * y i))
    (hg : ∀ i, ((charge c a P).w p s).ok a (g i))
    (idn : W.base J ^ (L*q * P) * waeval t' F =
      MvPolynomial.aeval (Sum.elim (fun i => W.base (y i))
        (fun i => (g i.1).slot i.2)) Q) :
    c.ok ((a * (L*q + (q + K) + 1)) * P)
      ((j^L * r) ^ (q * P) * waeval t ((move F δ).coeff e)) := by
  -- Spend H on clearing Q; the remaining loss pays for translation.
  have hpaid : 2 * (E * e) ≤ q * P := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul hq he.le
  obtain ⟨H, pay⟩ := Nat.exists_eq_add_of_le' (show E * e ≤ q * P by omega)

  let x := Sum.elim (fun i => W.base (y i)) (fun i : I × Fin s => (g i.1).slot i.2)
  let w : S ⊕ I × Fin s → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  let v : S ⊕ I × Fin s → ℕ := Sum.elim (fun _ => 0) (fun i => p ^ i.2.val)
  have base {y : W p s (Disk R P)} (h : ((charge c a P).w p s).ok a y) :
      (charge c a P).ok a (W.base y) := by simpa [W.base_apply] using h 0
  have bound : (charge c a P).ok (a * (H + K * P))
      (W.base b ^ H * MvPolynomial.aeval x Q) := by
    refine clearing (base hb) x w v Q (fun z => ?_) ?_ (fun d hd => ⟨?_, (cost d hd).2⟩)
    · rw [← scalars]
      exact ok_embed (hc _)
    · rintro (i | i)
      · simpa [x, w, v] using base (hy i)
      · simpa [x, w, v] using hg i.1 i.2
    · have h : 2 * Finsupp.weight w d ≤ q * P := by
        apply Nat.le_of_mul_le_mul_left _ hL
        rw [← Nat.mul_assoc, ← Nat.mul_assoc L q]
        exact (cost d hd).1
      omega

  -- Switch back to shifted pilot.
  dsimp only [x] at bound
  rw [← idn] at bound
  have high := ((base hu).pow (L*q * P)).mul bound
  rw [mul_left_comm (W.base u ^ _), ← mul_assoc _ (W.base J ^ _),
    ← mul_pow, ← map_mul, hj, hr] at high
  obtain ⟨G, hG, coeff⟩ := Taylor (P := P) (r^E) t F δ
  have rep : (mk G : Disk R P) = waeval t' F := by
    rw [funext ht]
    simpa only [map_mul, map_pow, hr] using hG
  let scale := r^H * j^(L*q * P)
  have scaled : (charge c a P).ok (a * (L*q * P) + a * (H + K*P))
      (mk (C scale * G)) := by
    rw [map_mul, rep]
    change (charge c a P).ok _ (embed scale * _)
    unfold scale
    rw [map_mul, map_pow, map_pow, mul_assoc (embed r ^ _)]
    exact high
  have low := ok_coeff scaled he
  rw [coeff_C_mul, coeff] at low
  have eq : scale * (r^E)^e = (j^L * r) ^ (q * P) := by
    rw [mul_pow, ← pow_mul j, ← Nat.mul_assoc]
    unfold scale
    rw [mul_comm (r ^ H), mul_assoc (j ^ _), ← pow_mul, ← pow_add, ← pay]
  rw [← mul_assoc scale, eq] at low
  refine low.mono ?_
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc a]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  omega

end Disk
end

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
