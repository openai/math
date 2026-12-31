module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal.Base
public import OAI.NumberTheory.Langlands.Period.Classic.Crystalline
public import OAI.NumberTheory.Langlands.Period.Closure
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.RingTheory.Flat.Basic

/-!
# Crystalline rank: producing the integral period matrix

See `Claim` and `transmit`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal

open Algebra TensorProduct Module

open Filter

/-! ## Setup -/

section

variable {p : ℕ} [Fact p.Prime]
  {E : Type} [Field E] [Algebra ℚ_[p] E]
  {A : Type} [CommRing A] [Algebra ℚ_[p] A]
  {C : Type} [CommRing C] [Algebra ℚ_[p] C]
  {D : Type} [AddCommGroup D] [Module E D]
  {B : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B]
  {e : Type} [Fintype e] [DecidableEq e]
  {r : ℕ}

/-- Extend a map by coefficients. -/
def withE (E : Type) [Field E] [Algebra ℚ_[p] E] (ι : A →ₐ[ℚ_[p]] C) :
    E ⊗[ℚ_[p]] A →ₐ[E] E ⊗[ℚ_[p]] C :=
  Algebra.TensorProduct.map (AlgHom.id E E) ι

variable (O : ValuationSubring E) (j : Seam p →ₐ[ℤ_[p]] B) (β : Basis e ℚ_[p] E)
  (ι : A →ₐ[ℚ_[p]] C) (ω : A →ₐ[ℚ_[p]] B)
  (col : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] C)

/-- Period columns have entries in B_cris⁺ with coefficients. -/
def Positive : Prop :=
  ∀ x i, col x i ∈ Set.range (withE E ι)

/-- Period columns for an independent list have a left inverse. -/
def Splits : Prop :=
  ∀ b (a : Fin b → D), LinearIndependent E a →
    ∃ L : Matrix (Fin b) (Fin r) (E ⊗[ℚ_[p]] C),
      L * Matrix.of (fun i k => col (a k) i) = 1

variable (pos : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] A)

/-- Simultaneous clearing after scaling by pⁿ on the O-span of any list. -/
def Clears : Prop :=
  ∀ b (a : Fin b → D), ∀ᶠ n : ℕ in atTop,
    ∀ c : Fin b → E, (∀ k, c k ∈ O) →
      ∀ i, (p : E) ^ n • withE E ω (pos (∑ k, c k • a k) i) ∈ slab O j

/-- Expansion and positive lift; period setup for every list, for
any nonzero scalar clearing those columns into the integral subring. -/
def Ready : Prop :=
  ∃ (f : slab O j →+* Matrix e e (Seam p)) (v : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] A),
    Expands O j β f ∧
    (∀ x i, withE E ι (v x i) = col x i) ∧
    Clears O j ω v ∧
    ∀ b (a : Fin b → D) (s : E) (P : Matrix (Fin r) (Fin b) (slab O j)),
      s ≠ 0 →
      (∀ i k, (P i k).1 = s • withE E ω (v (a k) i)) →
      Setup p (feed O j) f P (count E a)

end

/-! ## Statement -/

section

open Period.Classic
open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

/-- From
* a map B_cris⁺ → S[1/p] (t and μ associate there),
* positive period columns with the splitting property,

produce the integral period matrix with rank certificate, for any
integral basis of coefficients. See `Ready` and `Setup`. -/
def Claim : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {E : Type} [Field E] [Algebra ℚ_[p] E]
    {D : Type} [AddCommGroup D] [Module E D]
    {B : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B]
    [IsScalarTower ℤ_[p] ℚ_[p] B]
    {e : Type} [Fintype e] [DecidableEq e]
    {r : ℕ}
    (O : ValuationSubring E) (j : Seam p →ₐ[ℤ_[p]] B) (β : Basis e ℚ_[p] E)
    (ω : plus p →ₐ[ℚ_[p]] B)
    (col : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] C p),
    IntegralBasis O β →
    Inverts j →
    Associated (j (toSeam p (mu p))) (ω (tplus p)) →
    Splits col →
    Positive (C.ofPlus p) col →
    Ready O j β (C.ofPlus p) ω col

end

/-! ## Proof (general rings) -/

section

section

variable {R S : Type} [CommRing R] [CommRing S] {r b : ℕ}

/-- Left inverse up to powers of s. -/
private def Left (s : R) (P : Matrix (Fin r) (Fin b) R) :=
  ∃ (k : ℕ) (L : Matrix (Fin b) (Fin r) R), L * P = s ^ k • 1

private def Clearing (f : R →+* S) (s : R) :=
  ∀ x : S, ∀ᶠ k : ℕ in atTop, f s ^ k * x ∈ Set.range f

private theorem clearing (f : R →+* S) (s : R)
    (h : ∀ x : S, ∃ k : ℕ, f s ^ k * x ∈ Set.range f) :
    Clearing f s := by
  intro x
  obtain ⟨k, y, hy⟩ := h x
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨s ^ a * y, by rw [map_mul, map_pow, hy, ← mul_assoc, ← pow_add, add_comm]⟩

variable {s : R} {P : Matrix (Fin r) (Fin b) R}

private theorem Left.dvd (h : Left s P) {u : R} (hd : s ∣ u) : Left u P := by
  obtain ⟨k, L, hL⟩ := h
  obtain ⟨a, rfl⟩ := hd
  exact ⟨k, a ^ k • L, by rw [Matrix.smul_mul, hL, smul_smul, mul_pow, mul_comm]⟩

private theorem Left.scale (h : Left s P) {u : R} (hu : IsUnit u) : Left s (u • P) := by
  obtain ⟨k, L, hL⟩ := h
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  exact ⟨k, v • L, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hv, one_smul, hL]⟩

private theorem map_rhs (f : R →+* S) (s : R) (k : ℕ) :
    (s ^ k • (1 : Matrix (Fin b) (Fin b) R)).map f = f s ^ k • 1 := by
  rw [Matrix.map_smulₛₗ f f _ (map_mul f _), Matrix.map_one _ (map_zero f) (map_one f), map_pow]

private theorem Left.map (h : Left s P) (f : R →+* S) : Left (f s) (P.map f) := by
  obtain ⟨k, L, hL⟩ := h
  exact ⟨k, L.map f, by rw [← Matrix.map_mul, hL, map_rhs]⟩

private theorem descend (f : R →+* S) (hf : Function.Injective f) (hc : Clearing f s)
    (h : Left (f s) (P.map f)) : Left s P := by
  obtain ⟨k, L, hL⟩ := h
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => hc (L i j)).exists
  choose m hm using hn
  let M := Matrix.of m
  have hM : M.map f = f s ^ n • L := Matrix.ext hm
  refine ⟨n + k, M, Matrix.map_injective hf ?_⟩
  dsimp only
  rw [Matrix.map_mul, hM, Matrix.smul_mul, hL, map_rhs, smul_smul, pow_add]

end

variable {p : ℕ} [Fact p.Prime]
  {E : Type} [Field E] [Algebra ℚ_[p] E]
  {A : Type} [CommRing A] [Algebra ℚ_[p] A]
  {C : Type} [CommRing C] [Algebra ℚ_[p] C]
  {D : Type} [AddCommGroup D] [Module E D]
  {B : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B]
  {e : Type} [Fintype e] [DecidableEq e]
  {r b : ℕ}
  {O : ValuationSubring E} {j : Seam p →ₐ[ℤ_[p]] B} {β : Basis e ℚ_[p] E}
  {ι : A →ₐ[ℚ_[p]] C} {ω : A →ₐ[ℚ_[p]] B}
  {col : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] C}
  {v : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] A}

/-! In what follows think A=B_cris⁺, C=B_cris, ι inclusion,
t the Fontaine element, B=S[1/p], col the period columns, v their lift to A. -/

private theorem withE_injective (h : Function.Injective ι) :
    Function.Injective (withE E ι) :=
  TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := ℚ_[p]) (M := E))
    ι.toLinearMap Function.injective_id h

private theorem withE_tmul (x : E) (y : A) :
    withE E ι (x ⊗ₜ[ℚ_[p]] y) = x ⊗ₜ[ℚ_[p]] ι y := by
  unfold withE
  rw [Algebra.TensorProduct.map_tmul]
  rfl

private theorem withE_clear {t : A} (h : Clearing ι.toRingHom t) :
    Clearing (withE E ι).toRingHom ((1 : E) ⊗ₜ[ℚ_[p]] t) := by
  intro z
  induction z with
  | tmul x y =>
    filter_upwards [h y] with n hn
    rcases hn with ⟨r, hr : ι r = _⟩
    refine ⟨x ⊗ₜ[ℚ_[p]] r, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, withE_tmul, hr,
      Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy =>
    filter_upwards [hx, hy] with n h1 h2
    rw [mul_add]
    exact add_mem (s := (withE E ι).toRingHom.range) h1 h2

private theorem exists_lift (h : Function.Injective ι) (hp : Positive ι col) :
    ∃ v : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] A, ∀ x i, withE E ι (v x i) = col x i := by
  choose l hl using hp
  refine ⟨⟨⟨l, ?_⟩, ?_⟩, hl⟩
  · intro x y
    ext i
    apply withE_injective h
    rw [Pi.add_apply, map_add, hl, hl, hl, map_add, Pi.add_apply]
  · intro s x
    change l _ = s • l x
    ext i
    apply withE_injective h
    rw [Pi.smul_apply, map_smul, hl, hl, map_smul, Pi.smul_apply]

private def Covers (O : ValuationSubring E) (j : Seam p →ₐ[ℤ_[p]] B) :=
  ∀ x : E ⊗[ℚ_[p]] B, ∀ᶠ n : ℕ in atTop,
    (p : E ⊗[ℚ_[p]] B) ^ n * x ∈ slab O j

private theorem Covers.of_exists (h : ∀ x : E ⊗[ℚ_[p]] B, ∃ n : ℕ,
    (p : E ⊗[ℚ_[p]] B) ^ n * x ∈ slab O j) : Covers O j := by
  intro x
  rcases h x with ⟨k, hk⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_assoc]
  exact mul_mem (pow_mem (natCast_mem _ _) _) hk

private theorem Covers.key_clear (h : Covers O j) :
    Clearing (slab O j).subtype (feed O j (key p)) := by
  intro x
  filter_upwards [h x] with n hn
  simp only [key, map_mul, map_natCast, mul_pow]
  rw [mul_comm ((p : E ⊗[ℚ_[p]] B) ^ _), mul_assoc]
  exact ⟨feed O j _ ^ n * ⟨_, hn⟩, by rw [map_mul, map_pow]; rfl⟩

private theorem smul_slab {c : E} {x : E ⊗[ℚ_[p]] B} (hc : c ∈ O) (hx : x ∈ slab O j) :
    c • x ∈ slab O j := by
  rw [Algebra.smul_def]
  exact mul_mem (partO O j hc).property hx

/-- An entry after transmission and scaling. -/
private def signal (ω : A →ₐ[ℚ_[p]] B) (v : D →ₗ[E] Fin r → E ⊗[ℚ_[p]] A)
    (s : E) (i : Fin r) : D →ₗ[E] E ⊗[ℚ_[p]] B :=
  s • ((withE E ω).toLinearMap.comp ((LinearMap.proj i).comp v))

private theorem Covers.clears (h : Covers O j) : Clears O j ω v := by
  intro b a
  have H : ∀ᶠ n : ℕ in atTop, ∀ k i, signal ω v ((p : E) ^ n) i (a k) ∈ slab O j := by
    refine eventually_all.2 fun k => eventually_all.2 fun i => ?_
    filter_upwards [h (withE E ω (v (a k) i))] with n hn
    change (p : E) ^ n • withE E ω _ ∈ _
    rw [Algebra.smul_def, map_pow, map_natCast]
    exact hn
  filter_upwards [H] with n hn c hc i
  change signal ω v _ i (∑ k, _) ∈ _
  rw [map_sum]
  apply sum_mem
  intro k _
  rw [map_smul]
  exact smul_slab (hc k) (hn k i)

private theorem dvd_key {t : A}
    (ha : Associated (j (toSeam p (mu p))) (ω t)) :
    (withE E ω).toRingHom ((1 : E) ⊗ₜ[ℚ_[p]] t) ∣
      (slab O j).subtype (feed O j (key p)) := by
  change withE E ω _ ∣ ((1 : E) ⊗ₜ[ℚ_[p]] j (key p))
  rw [withE_tmul]
  apply map_dvd Algebra.TensorProduct.includeRight
  rw [key, map_mul]
  exact dvd_mul_of_dvd_right ha.symm.dvd _

/-- Core descent for an independent list:
clear t from crystalline left inverse, apply ω, then clear p into the slab. -/
private theorem independent [Nontrivial C] (hi : Function.Injective ι)
    {t : A} (hc : Clearing ι.toRingHom t)
    (ha : Associated (j (toSeam p (mu p))) (ω t))
    (h : Splits col) (hy : Covers O j)
    (hv : ∀ x i, withE E ι (v x i) = col x i)
    {a : Fin b → D} {s : E} (hs : s ≠ 0)
    {P : Matrix (Fin r) (Fin b) (slab O j)}
    (hP : ∀ i k, (P i k).1 = signal ω v s i (a k))
    (hind : LinearIndependent E a) :
    b ≤ r ∧ Left (feed O j (key p)) P := by
  obtain ⟨L, hL⟩ := h b a hind
  have : Nontrivial (E ⊗[ℚ_[p]] C) := by
    apply Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    exact RingHom.injective _
  refine ⟨rankCondition_iff_matrix.mp inferInstance r b _ L hL, ?_⟩
  let V := Matrix.of fun i k => v (a k) i
  have hv' : V.map (withE E ι).toRingHom = Matrix.of (fun i k => col (a k) i) :=
    Matrix.ext (fun _ _ => hv _ _)
  have left : Left ((1 : E) ⊗ₜ[ℚ_[p]] t) V := by
    apply descend _ (withE_injective hi) (withE_clear hc)
    exact ⟨0, L, by rw [hv', hL, pow_zero, one_smul]⟩
  apply descend _ Subtype.val_injective hy.key_clear
  have hP' : P.map (slab O j).subtype =
      algebraMap E (E ⊗[ℚ_[p]] B) s • (V.map (withE E ω).toRingHom) := by
    refine Matrix.ext fun i k => ?_
    simpa [signal, Algebra.smul_def, V] using hP i k
  rw [hP']
  exact ((left.map _).dvd (dvd_key ha)).scale ((isUnit_iff_ne_zero.mpr hs).map _)

/-- Keep an independent list of pivots generating the others integrally.
This gives both factorization and a projection for detecting lower rank. -/
private theorem certify [ExpansionAPI] (s₀ : slab O j)
    (a : Fin b → D) (w : Fin r → D →ₗ[E] E ⊗[ℚ_[p]] B)
    (P : Matrix (Fin r) (Fin b) (slab O j))
    (hP : ∀ i k, (P i k).1 = w i (a k))
    (ind : ∀ g : Fin (count E a) → Fin b, LinearIndependent E (a ∘ g) →
      count E a ≤ r ∧ Left s₀ (P.submatrix id g)) :
    count E a ≤ r ∧ Certificate P (count E a) s₀ := by
  obtain ⟨g, hg, h⟩ := ExpansionAPI.pivots O a
  obtain ⟨hle, k, L, hL⟩ := ind g hg
  choose c hc hc' using h
  refine ⟨hle, ⟨P.submatrix id g, Matrix.of (fun i k => partO O j (hc k i)), ?_⟩,
    L, Matrix.submatrix 1 (Equiv.refl (Fin b)) g, k, ?_⟩
  · refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_apply]
    apply (slab O j).subtype_injective
    rw [map_sum]
    change (P i k).1 = _
    rw [hP, hc', map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_mul]
    rw [Algebra.smul_def, ← hP, mul_comm]
    rfl
  · rw [Matrix.mul_assoc, Matrix.mul_submatrix_one]
    exact hL

variable [ExpansionAPI] [IsScalarTower ℤ_[p] ℚ_[p] B] [Nontrivial C]

private theorem produce (hi : Function.Injective ι) (t : A)
    (hc : ∀ x : C, ∃ n : ℕ, ι t ^ n * x ∈ Set.range ι)
    (hb : IntegralBasis O β) (hj : Inverts j)
    (ha : Associated (j (toSeam p (mu p))) (ω t))
    (h : Splits col) (hp : Positive ι col) :
    Ready O j β ι ω col := by
  obtain ⟨⟨f, hf⟩, hy'⟩ := ExpansionAPI.both hb hj
  have hy := Covers.of_exists hy'
  obtain ⟨v, hv⟩ := exists_lift hi hp
  refine ⟨f, v, hf, hv, hy.clears, ?_⟩
  intro b a s P hs hP
  have hind := certify (feed O j (key p)) a (signal ω v s) P hP fun g =>
    independent hi (clearing _ t hc) ha h hy hv hs (fun _ _ => hP _ _)
  exact ⟨β.index_nonempty, hf.scalar, hind.2, hind.1⟩

end

/-! ## Proof for B_cris -/

open Period.Classic
open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

theorem transmit [ExpansionAPI] : Claim := by
  intro p _ E _ _ D _ _ B _ _ _ _ e _ _ r O j β ω col hb hj ha h hp
  refine produce (C.ofPlus_injective p) (tplus p) ?_ hb hj ha h hp
  rw [C.u_eq]
  exact C.clears

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal
