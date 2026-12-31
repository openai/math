module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport.Expand
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport.Taylor

/-!
# Models
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Finset

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

/-- A norm-preserving substitution fixing residue constants. -/
structure IsMove (j : F p →+* F p) : Prop where
  norm (x) : ‖j x‖ = ‖x‖
  fix : ∀ (x) (n : ℕ), 1 < n → x ^ n = x → j x = x

/-- A clean mixed-characteristic polynomial model together with a tilt polynomial. -/
structure Model (π a : K) (P : (Cp p)[X]) (Q : (F p)[X]) : Prop where
  integral : Gauss p P 0 0
  orbit (i) : i ∈ K.tail 0 → P.eval (K.inc (i π)) = K.inc (i a)
  clean : Clean p P (e K)
  near {z} (hz : Deep p z 0) :
    Deep p ((Q.eval z).sharp - P.eval z.sharp) 1
  moves (j) : IsMove j → ∀ z, Q.eval (j z) = j (Q.eval z)

/-- Series polynomial of bounded degree. -/
def finitePoly {R : Type} [Semiring R] {n : ℕ} (b : Fin n → R) : R[X] :=
  ∑ i, monomial i.val (b i)

lemma finite_coeff {R : Type} [Semiring R] {n : ℕ} (b : Fin n → R) (i) :
    (finitePoly b).coeff i = if h : i < n then b ⟨i, h⟩ else 0 := by
  rw [finitePoly, finsetSum_coeff]
  simp [coeff_monomial]
  split
  · rename_i h
    rw [Fintype.sum_eq_single ⟨i, h⟩]
    · simp
    · exact fun j hj ↦ ite_eq_right (fun e ↦ hj (Fin.ext e))
  · exact sum_eq_zero (fun j _ ↦ ite_eq_right (by omega))

lemma finite_eval {R : Type} [CommSemiring R] {n : ℕ} (b : Fin n → R) (x) :
    (finitePoly b).eval x = ∑ i, b i * x ^ i.val := by
  simp [finitePoly, eval_finsetSum]

lemma nat_integer (n : ℕ) (h : (n : Cp p) ≠ 0) :
    ∃ r : ℤ, Depth p (n : Cp p) r := by
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p))] at *
  exact ⟨_, LExt.depth_iff.mpr ((Ram.depth_algebraMap _ _ _).trans
    (Ram.depth_eq_ordInt (fun e ↦ h (by rw [e, map_zero]))))⟩

lemma good_clean (b : Fin (e K) → K) (hb : ∀ i, Good K (b i)) :
    Clean p (finitePoly fun i ↦ K.inc (b i)) (e K) := by
  intro k i
  rw [hasseDeriv_coeff, finite_coeff]
  split
  · rename_i h
    intro hz
    obtain ⟨r, m⟩ := nat_integer _ (left_ne_zero_of_mul hz)
    obtain ⟨s, z⟩ := (hb ⟨_, h⟩).integer (fun he ↦ hz (by rw [he, map_zero, mul_zero]))
    refine ⟨by omega, r + s, ?_⟩
    push_cast
    apply m.mul
    rw [Depth, K.norm_inc]
    exact z
  · simp

lemma deep_of_match {x : F p} {a : Cp p}
    (h : Deep p a 0) (m : Deep p (x.sharp - a) 1) : Deep p x 0 := by
  have := (m.mono zero_le_one).add h
  rwa [sub_add_cancel, Deep, Tilt.norm_sharp] at this

lemma match_add {x y : F p} {a b : Cp p}
    (h : Deep p a 0) (m : Deep p (x.sharp - a) 1)
    (k : Deep p b 0) (n : Deep p (y.sharp - b) 1) :
    Deep p ((x + y).sharp - (a + b)) 1 := by
  have hx := deep_of_match h m
  have hy := deep_of_match k n
  have e := (LExt.sharp_err (hx.add hy) hy).symm
  rw [add_sub_cancel_right, sub_sub, add_comm y.sharp] at e
  exact e.trans (by rw [add_sub_add_comm]; exact m.add n)

lemma match_sum {I : Type} {f : I → F p} {g : I → Cp p}
    (hg : ∀ i, Deep p (g i) 0) (m : ∀ i, Deep p ((f i).sharp - g i) 1)
    (s : Finset I) :
    Deep p ((∑ i ∈ s, f i).sharp - ∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact match_add (hg i) (m i) (deep_sum fun i _ ↦ hg i) ih

lemma model {π a : K} (hπ : IsUnif π) (ha : Deep p a 0) :
    ∃ P Q, Model K π a P Q := by
  obtain ⟨b, hb, eval⟩ := expand hπ ha
  choose u hu r using fun i ↦ (hb i).lifts
  have bi (i) : Deep p (K.inc (b i)) 0 := by
    rw [Deep, K.norm_inc]
    exact (hb i).integral
  refine ⟨_, finitePoly u, ⟨?_, ?_, good_clean K b hb, ?_, ?_⟩⟩
  · apply Gauss.integral
    intro i
    rw [finite_coeff]
    split
    · exact bi _
    · exact deep_zero
  · intro j hj
    rw [finite_eval, ← eval, series, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul, map_pow, (hb i).fix j hj, map_mul, map_pow]
  · intro z hz
    rw [finite_eval, finite_eval]
    have t (i : ℕ) : Deep p (z.sharp ^ i) 0 :=
      Deep.pow_zero (by rwa [Deep, Tilt.norm_sharp]) i
    apply match_sum (fun i ↦ (bi i).mul_of_zero (t _))
    intro i
    rw [map_mul, map_pow, ← sub_mul]
    exact (r i).mul_of_zero (t _)
  · intro j h z
    rw [finite_eval, finite_eval, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul, map_pow, h.fix _ _ (one_lt_resCard K) (hu i)]

open LExt

variable {K} [Theory p]

lemma jet_bound {π : K} (hπ : IsUnif π) {P : (Cp p)[X]} (hP : Gauss p P 0 0)
    {c b : ℝ} (hc : 0 ≤ c) (hb : c ≤ b)
    (roots : ∀ i ∈ K.tail c, P.eval (K.inc (i π)) = 0) :
    Gauss p (taylor (K.inc π) P) (K.ht b) (b - c) := by
  classical
  let := Fintype.ofFinite (K.tail c)
  have sum := K.sum_tail_cap hc hb
  rw [finsum_eq_sum_of_fintype] at sum
  have bound : b - c ≤ ∑ i : K.tail c, K.cap b i := by
    linarith [K.out_le hc]
  apply Gauss.mono _ bound
  apply Gauss.roots univ (fun i : K.tail c ↦ K.inc (i.val π)) _ hP
    (K.ht_nonneg (hc.trans hb)) _ (fun i _ ↦ roots i.val i.prop)
  · intro i _
    rw [Deep, K.norm_inc, K.norm_act]
    exact deep_zero_iff.mpr hπ.norm_lt_one.le
  · intro i j e
    ext : 1
    by_contra h
    have d := K.depth_touch hπ
      (K.tail_anti hc ((K.tail c).mul_mem ((K.tail c).inv_mem i.prop) j.prop)) h
    exact d.ne_zero (sub_eq_zero.mpr (K.inc.injective e))
  · intro i _
    rw [cap, ← WithTop.coe_le_coe, Ram.coe_clip]
    exact min_le_left _ _
  · intro i _
    rw [← map_sub, Deep, K.norm_inc]
    by_cases h : i.val = 1
    · rw [h, AlgEquiv.one_apply, sub_self]
      exact deep_zero
    rw [K.cap_of_ne _ h]
    exact (K.depth_disp hπ (K.tail_anti hc i.prop) h).symm.deep.mono (min_le_right _ _)
  · rw [Deep, K.norm_inc]
    exact deep_zero_iff.mpr hπ.norm_lt_one.le

namespace Model

variable {π a : K} {P : (Cp p)[X]} {Q : (F p)[X]}

lemma variation (m : Model K π a P Q) (hπ : IsUnif π) (ha : Deep p a 0)
    {c b : ℝ} (hc : 0 ≤ c) (hb : c + 1 ≤ b)
    (fix : ∀ i ∈ K.tail c, i a = a)
    {x y : Cp p} (hx : Deep p x (K.ht 1)) (hy : Deep p (y - x) (K.ht b)) :
    Deep p (P.eval y - P.eval x) 1 := by
  have ha' : Deep p (K.inc a) 0 := by rwa [Deep, K.norm_inc]
  have jet := jet_bound hπ (m.integral.sub (Gauss.constant ha'))
    hc (show c ≤ b by linarith)
    (fun i hi ↦ by rw [eval_sub, m.orbit i (K.tail_anti hc hi), fix i hi, eval_C, sub_self])
  have u : K.ht 1 = (e K : ℝ)⁻¹ := by simp [e, ht]
  rw [u] at hx
  have hπ' : Depth p (K.inc π) (e K : ℝ)⁻¹ := by
    rw [← u, Depth, K.norm_inc]
    exact K.depth_unif hπ
  exact (m.clean.variation hπ' _ jet hx hy).mono (by linarith)

lemma defect (m : Model K π a P Q) (hπ : IsUnif π) {n : ℕ} (ha : a ^ n = p)
    {b} (hb : 0 ≤ b)
    {i} (hi : i ∈ K.tail 0)
    {x : Cp p} (hx : Deep p (x - K.inc (i π)) (K.ht b)) :
    Deep p (P.eval x ^ n - p) b := by
  have hp' : Deep p (p : Cp p) 0 := Gauss.cast_deep _
  have hπ' : IsUnif (i π) :=
    (ord_eq_ord.mpr (K.norm_act _ _)).trans hπ
  have jet := jet_bound hπ' ((m.integral.pow0 n).sub (Gauss.constant hp')) le_rfl hb
    (fun j hj ↦ by
      rw [eval_sub, eval_pow, ← AlgEquiv.mul_apply, m.orbit _ ((K.tail 0).mul_mem hj hi),
        ← map_pow, ← map_pow, ha, map_natCast, map_natCast, eval_C, sub_self])
  have := jet.eval hx
  rwa [taylor_eval_sub, eval_sub, eval_pow, eval_C, sub_zero] at this

end Model

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport
