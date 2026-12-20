module

public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import OAI.NumberTheory.RankCircuits.Over
public import OAI.NumberTheory.RankCircuits.WBase

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField IsLocalRing
variable {K : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {J : ℤ} {v : FinEmb K p}

abbrev WPrism.Shift (J : ℤ) := {j : ℤ // j ≤ J}
abbrev WPrism.Node (K : Type) [Field K] [NumberField K] (J : ℤ) :=
  Shift J × Gal(K/ℚ)

open WPrism
structure PrismRaw (v : FinEmb K p) (J : ℤ) where
  R : Type
  [ring : CommRing R]
  [isDomain : IsDomain R]
  [localRing : IsLocalRing R]
  u : R
  μ : ℝ
  map : R →+* Ainf p
  e : WPrism.Shift J → ℕ
  Xi : WPrism.Shift J → R
  β : WPrism.Node K J → Over K R
  c : WPrism.Node K J → WPrism.Node K J → ℕ

namespace PrismRaw

attribute [instance] ring isDomain localRing

variable (P : PrismRaw v J)
abbrev T := Over K P.R
abbrev U : P.T := Over.ofL K P.u
def q := Nat.card (P.R ⧸ maximalIdeal P.R)


def ζ (j : Shift J) : P.R →+* Cp p := (W.ghost j.val).comp P.map

def changeColor (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p :=
  v.comp σ.toAlgHom.toRingHom

def eval (i : Node K J) : P.T →+* Cp p :=
  Over.lift (P.ζ i.1) ((changeColor v i.2).comp (algebraMap _ _))

@[simp] lemma eval_ofL (i : Node K J) (x : P.R) :
    P.eval i (Over.ofL K x) = P.ζ i.1 x := Over.lift_ofL ..

@[simp] lemma eval_ofR (i : Node K J) (x : 𝓞 K) :
    P.eval i (Over.ofR _ x) = v (i.2 x) := Over.lift_ofR ..

end PrismRaw

structure WPrism (v : FinEmb K p) (J : ℤ) extends PrismRaw v J where
  q_gt : 1 < toPrismRaw.q
  p_prime : Prime (p.val : toPrismRaw.R)
  u_prime : Prime toPrismRaw.u
  p_ndvd : ¬ (p.val : toPrismRaw.R) ∣ toPrismRaw.u
  u_ndvd : ¬ toPrismRaw.u ∣ (p.val : toPrismRaw.R)
  maximal : maximalIdeal toPrismRaw.R = Ideal.span {(p.val : toPrismRaw.R), toPrismRaw.u}
  μ_pos : 0 < toPrismRaw.μ
  teich : W.IsTeich (toPrismRaw.map toPrismRaw.u)
  teich_norm : ‖W.ghost 0 (toPrismRaw.map toPrismRaw.u)‖ = Real.exp (-toPrismRaw.μ)
  e_pos (j) : 0 < toPrismRaw.e j
  e_mul (j) : toPrismRaw.e j * toPrismRaw.μ = (p.val : ℝ) ^ (-j.val) * Real.log p.val

  ζ_lifts (j : Shift J) (x : K) (hx : ‖v x‖ ≤ 1) : ∃ r, toPrismRaw.ζ j r = v x
  /-- Exact equation. -/
  Xi_eq (j) : ∃ a b : R, IsUnit a ∧ IsUnit b ∧
    Xi j = p.val * a - u ^ e j * b
  prod_beta (j) : ∏ σ, β (j,σ) = Over.ofL K (Xi j)
  beta_reg (i) : IsRegular (β i)
  beta_dvd (i x) : β i ∣ x ↔ toPrismRaw.eval i x = 0
  U_not (i) : ¬ β i ∣ toPrismRaw.U
  p_not (i) : ¬ β i ∣ (p.val : toPrismRaw.T)
  beta_unit (i x) (h : ‖toPrismRaw.eval i x‖ = 1) :
    ∃ y, β i ∣ x*y - 1
  beta_card (i) : Nat.card (toPrismRaw.T ⧸ Ideal.span {β i, toPrismRaw.U}) = toPrismRaw.q
  c_eq {i k} (hne : i ≠ k) : ∃ a : R, IsUnit a ∧
    β i ∣ β k - toPrismRaw.U ^ c i k * Over.ofL K a
  c_symm (i k) : c i k = c k i
  c_self (i) : c i i = 0
  c_sum (j σ) : (∑ τ, (c (j,σ) (j,τ) : ℝ)) * μ =
    (p.val : ℝ) ^ (-j.val) * diffLog K p
  c_sum_ne (j σ j') (hne : j ≠ j') :
    ∑ τ, c (j,σ) (j',τ) = e (max j j')

  /-- Colliding branches couple via arithmetic Frobenius. -/
  c_residue {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m)
    (x : K) (hx : ‖v (i.2 x)‖ ≤ 1) :
    ‖v (k.2 x) - v (i.2 x) ^ (p.val ^ m)‖ < 1
  c_norm {i k} (h : 0 < c i k) (x : K) : ‖v (k.2 x)‖ = ‖v (i.2 x)‖
  c_frob (hu : Unram K p) {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m) :
    k.2 = frobeniusAt v ^ m * i.2
  /-- Positive different is not too tiny. -/
  ram_lb (h : ¬ Unram K p) : Real.log p.val / 2 ≤ diffLog K p

/-- Existence goals. -/
class PrismAPI : Prop where
  fine {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    (v : FinEmb K p) (J : ℤ) (ε : ℝ) (h : 0 < ε) :
    ∃ P : WPrism v J, P.μ < ε
  local_frac {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1) :
    ∃ a b : 𝓞 K, ‖v a‖ = 1 ∧ (a : K) * x = b


namespace WPrism
variable (P : WPrism v J)

lemma beta_prime (i) : Prime (P.β i) := by
  have : Nontrivial P.T := (P.eval i).domain_nontrivial
  refine ⟨(P.beta_reg i).ne_zero, ?_, ?_⟩
  · intro h; exact P.p_not i (h.dvd)
  · intro a b; simp [P.beta_dvd]

lemma eval_beta_ne_zero {i k} (hne : i ≠ k) : P.eval i (P.β k) ≠ 0 := by
  obtain ⟨a,ha,h⟩ := P.c_eq hne
  rw [P.beta_dvd, map_sub, sub_eq_zero] at h
  rw [h, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ ((P.beta_dvd ..).not.mp (P.U_not _)))
    ((ha.map _).map _).ne_zero

lemma beta_ndvd {i k} (hne : i ≠ k) : ¬ P.β i ∣ P.β k :=
  (P.beta_dvd ..).not.mpr (P.eval_beta_ne_zero hne)


lemma nat_unit (n : ℕ) (h : ¬ p.val ∣ n) : IsUnit (n : P.R) := by
  rw [← notMem_maximalIdeal]
  intro hn
  have hp : (p.val : P.R) ∈ maximalIdeal P.R := not_not.mp (mt notMem_maximalIdeal.mp P.p_prime.not_isUnit)
  have hc := (p.prop.coprime_iff_not_dvd.mpr h).isCoprime.map (Int.castRingHom P.R)
  simp only [map_natCast] at hc
  obtain ⟨a,b,h⟩ := hc
  exact (notMem_maximalIdeal.mpr isUnit_one) (h ▸ add_mem (Ideal.mul_mem_left _ _ hp)
    (Ideal.mul_mem_left _ _ hn))

lemma c_unram (hu : Unram K p) (j : Shift J) (σ τ : Gal(K/ℚ)) :
    P.c (j,σ) (j,τ) = 0 := by
  by_contra! h
  have eq := P.c_frob hu (Nat.pos_of_ne_zero h) 0 (by simp)
  have : τ = σ := by simpa using eq
  exact h (by rw [this, P.c_self])

lemma c_unram_lt (hu : Unram K p) {j j' : Shift J} (hlt : j < j')
    (m : ℕ) (hm : j'.val = j.val + m) (σ : Gal(K/ℚ)) :
    P.c (j,σ) (j',frobeniusAt v ^ m * σ) = P.e j' := by
  have h := P.c_sum_ne j σ j' hlt.ne
  rw [max_eq_right hlt.le, Finset.sum_eq_single (frobeniusAt v ^ m * σ)] at h
  · exact h
  · intro τ _ hn
    by_contra! hc
    exact hn (P.c_frob hu (Nat.pos_of_ne_zero hc) m hm)
  · simp

end WPrism
end OAI.NumberTheory.RankCircuits
