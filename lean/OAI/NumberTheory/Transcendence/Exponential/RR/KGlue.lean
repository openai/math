module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KPuiseux
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Laurent

/-!
# Gluing reduced idempotents, Part I: scalar polynomials
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open Polynomial LaurentSeries IsUltrametricDist

variable {k : Type} [Field k] {L : Line k}
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω]
variable {ι : k →+* Ω}

/-- Polynomial whose norm can be cancelled locally at clean centers. -/
inductive Comb (L : Line k) (ι : k →+* Ω) : k[X] → Prop
  | const (c : k) : ‖ι c‖ = 1 → Comb L ι (C c)
  | step (a : k) {P} : Clean L ι (some a) → Comb L ι P → Comb L ι ((X - C a) * P)

lemma eval_dominate {x y : Ω} (hx : IsGauss ι x) (hy : ‖y‖ ≤ 1) (P : k[X]) :
    ‖P.eval₂ ι y‖ ≤ ‖P.eval₂ ι x‖ :=
  Gauss.norm_eval_le hy P (hx.norm_coeff_le P)

lemma translate_gauss {x : Ω} (h : IsGauss ι x) {a} (ha : ‖ι a‖ ≤ 1) :
    IsGauss ι (ι a + x) := by
  have t (P : k[X]) (i) : ‖ι (P.coeff i)‖ ≤ ‖P.eval₂ ι (ι a + x)‖ := by
    have le := eval_dominate h
      ((norm_sub_le_max x (ι a)).trans (max_le h.norm_eq_one.le ha)) (taylor a P)
    refine (h.norm_coeff_le P i).trans ?_
    simpa [taylor_apply, eval₂_comp, add_comm x] using le
  refine ⟨le_antisymm ((norm_add_le_max ..).trans (max_le ha h.norm_eq_one.le))
    (by simpa using t X 1),t⟩

lemma gauss_linear {x : Ω} (hx : IsGauss ι x) (a : k) :
    ‖x - ι a‖ = max 1 ‖ι a‖ := by
  refine le_antisymm (by simpa only [hx.norm_eq_one] using norm_sub_le_max x (ι a)) (max_le ?_ ?_)
  · have := hx.norm_coeff_le (X-C a) 1
    rw [coeff_sub, eval₂_sub] at this
    simpa [coeff_C] using this
  · have := hx.norm_coeff_le (X-C a) 0
    rw [coeff_sub, eval₂_sub] at this
    simpa using this

lemma approx_lt {a c : Ω} (b : Ω) {s : ℝ} (h : ‖a-b‖ < s) (h' : ‖b-c‖ < s) :
    ‖a-c‖ < s := by
  simpa using (norm_add_le_max _ _).trans_lt (max_lt h h')

lemma approx_le {a c : Ω} (b : Ω) {s : ℝ} (h : ‖a-b‖ ≤ s) (h' : ‖b-c‖ ≤ s) :
    ‖a-c‖ ≤ s := by
  simpa using (norm_add_le_max _ _).trans (max_le h h')

namespace Comb

omit [IsUltrametricDist Ω] in
lemma mul {P Q} (h : Comb L ι P) (g : Comb L ι Q) : Comb L ι (P*Q) := by
  induction h with
  | step a ha _ ih => rw [mul_assoc]; exact step a ha ih
  | const c hc =>
    induction g with
    | step a ha _ ih => rw [mul_left_comm]; exact step a ha ih
    | const d hd => rw [← map_mul]; exact const _ (by simp [hc,hd])

lemma unit {P} (h : Comb L ι P) {x} (hx : IsGauss ι x) : ‖P.eval₂ ι x‖ = 1 := by
  induction h with
  | step a ha _ ih =>
    have hs : ‖ι a‖ ≤ 1 := ha.small
    rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, norm_mul, ih, gauss_linear hx,
      max_eq_left hs, one_mul]
  | const c hc => simpa

lemma approx [IsAlgClosed k] (hl : Good L ι) {x} (hx : IsGauss ι x) (P : k[X])
    (h : ‖P.eval₂ ι x‖ = 1) :
    ∃ Q, Comb L ι Q ∧ ‖P.eval₂ ι x - Q.eval₂ ι x‖ < 1 := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hd0 : P.natDegree = 0
    · refine ⟨P, ?_, by simp⟩
      rw [eq_C_of_natDegree_eq_zero hd0] at h ⊢
      exact const _ (by simpa using h)
    have pos : 0 < P.natDegree := Nat.pos_of_ne_zero hd0
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp pos).ne'

    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr ha
    rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at h ⊢
    rw [norm_mul, gauss_linear hx] at h
    have hlt : Q.natDegree < n := by
      have : Q ≠ 0 := by rintro rfl; simp at h
      rw [← hd, natDegree_mul (X_sub_C_ne_zero _) this, natDegree_X_sub_C]; omega
    by_cases hs : ‖ι a‖ ≤ 1
    · rw [max_eq_left hs, one_mul] at h
      obtain ⟨b,hb,e⟩ := hl.clean_close hs
      obtain ⟨R,hR,t⟩ := ih _ hlt Q h rfl
      refine ⟨_, step b hb hR, ?_⟩
      rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_C]
      apply approx_lt ((x-ι a) * R.eval₂ ι x)
      · rw [← mul_sub, norm_mul, gauss_linear hx, max_eq_left hs, one_mul]; exact t
      · rw [← sub_mul, norm_mul, hR.unit hx, mul_one, sub_sub_sub_cancel_left, norm_sub_rev,
          ← map_sub]; exact e
    · push Not at hs
      rw [max_eq_right hs.le] at h
      obtain ⟨R,hR,t⟩ := ih _ ((natDegree_C_mul_le (-a) Q).trans_lt hlt) (C (-a)*Q)
        (by rw [eval₂_mul, eval₂_C, norm_mul, map_neg, norm_neg, h]) rfl
      refine ⟨R,hR,approx_lt _ ?_ t⟩
      rw [eval₂_mul,eval₂_C,map_neg,← sub_mul,sub_neg_eq_add,sub_add_cancel,norm_mul,
        hx.norm_eq_one,one_mul]
      exact lt_of_not_ge (fun ge => (one_lt_mul_of_lt_of_le hs ge).ne' h)

end Comb

/-- Analysis set-up. -/
structure Lab (L : Line k) (Ω : Type) [NontriviallyNormedField Ω] where
  v : AbsoluteValue k ℝ
  ultra : IsNonarchimedean v
  σ : k⸨X⸩ →+* Ω
  gauss : IsLaurentGauss v σ
  good : Good L (σ.comp HahnSeries.C)

variable {Y : Cover L}

abbrev Lab.i (B : Lab L Ω) : k →+* Ω := B.σ.comp HahnSeries.C

structure Test (B : Lab L Ω) (Y : Cover L) where
  z : Option k
  e : ℕ+
  clean : Clean L B.i z
  uw : Y.Unwinds (.id k) z e

namespace Test

variable {B : Lab L Ω}

abbrev Br (t : Test B Y) := Y.Branch (.id k) t.z t.e

def w (t : Test B Y) : Ω := B.σ (Line.coord t.z t.e)

def sub (t : Test B Y) : k[X] →+* k⸨X⸩ :=
  (L.subst (.id k) t.z t.e).toRingHom.comp (algebraMap k[X] L.R)

theorem gauss (t : Test B Y) : IsGauss B.i t.w := by
  let u : k⸨X⸩ := HahnSeries.single (t.e:ℤ) 1
  have hu : IsGauss B.i (B.σ u) := by
    have := B.gauss.isGauss.pow t.e.pos
    rw [← map_pow, HahnSeries.single_pow] at this
    simpa [u] using! this
  have h := t.clean.small
  rw [w]
  cases hz : t.z with
  | some z =>
    rw [Line.coord_some,map_add]
    rw [hz] at h
    exact translate_gauss hu h
  | none =>
    have := hu.inv
    rw [← map_inv₀] at this
    simpa [u] using this

omit [IsUltrametricDist Ω] in
theorem eval (t : Test B Y) (P) : B.σ (t.sub P) = P.eval₂ B.i t.w := by
  rw [sub, RingHom.comp_apply, Sol.coe_toRingHom, L.subst_poly, hom_eval₂]
  rfl

omit [IsUltrametricDist Ω] in
theorem bounded (t : Test B Y) (P) : LaurentBounded B.v (t.sub P) := by
  induction P using Polynomial.induction_on' with
  | add p q h g => rw [map_add]; exact h.add g
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : t.sub (C a) = HahnSeries.C a := by
      rw [sub, RingHom.comp_apply, Sol.coe_toRingHom, L.subst_poly, eval₂_C]
      rfl
    have hX : LaurentBounded B.v (t.sub X) := by
      rw [sub, RingHom.comp_apply, Sol.coe_toRingHom, L.subst_poly, eval₂_X]
      cases t.z with
      | none => exact LaurentBounded.single ..
      | some z => exact (LaurentBounded.C ..).add (.single ..)
    rw [hC]
    apply LaurentBounded.mul (.C ..) _ B.ultra
    induction n with
    | zero => rw [pow_zero]; exact .one _
    | succ n ih => rw [pow_succ]; exact ih.mul hX B.ultra

omit [IsUltrametricDist Ω] in
lemma finite (t : Test B Y) {a} (h : t.z = some a) (P) :
    HasOrder (t.sub P) 0 ∧ (t.sub P).coeff 0 = P.eval a := by
  rw [sub, RingHom.comp_apply, Sol.coe_toRingHom, h]
  exact ⟨L.hasOrder_subst_some .., L.coeff_subst_zero ..⟩

omit [IsUltrametricDist Ω] in
lemma infinite (t : Test B Y) (h : t.z = none) (P) (n : ℕ) :
    (t.sub P).coeff (-(n:ℤ) * t.e) = P.coeff n := by
  rw [sub, RingHom.comp_apply, Sol.coe_toRingHom, h]
  exact L.coeff_subst_none ..

omit [IsUltrametricDist Ω] in
lemma exists_eq [IsAlgClosed k] [CharZero k] {z} (hz : Clean L B.i z) :
    ∃ t : Test B Y, t.z = z := by
  obtain ⟨e,h⟩ := Y.exists_unwinds (.id k) z
  exact ⟨⟨z,e,hz,h⟩,rfl⟩

end Test

variable [IsAlgClosed k] [CharZero k] {B : Lab L Ω}

lemma divide (F : Test B Y → k⸨X⸩)
    (hb : ∀ t, LaurentBounded B.v (F t))
    (hf : ∀ t a, t.z = some a → HasOrder (F t) 0)
    {ε : ℝ} {P} (hp : Comb L B.i P)
    (R : k[X])
    (h : ∀ t, ‖B.σ (t.sub R - t.sub P * F t)‖ ≤ ε) :
    ∃ Q : k[X], ∀ t, ‖B.σ (t.sub Q - F t)‖ ≤ ε := by
  induction hp generalizing R with
  | const c hc =>
    refine ⟨C c⁻¹ * R, fun t => ?_⟩
    have := h t
    rw [map_sub, map_mul, t.eval, t.eval, eval₂_C] at this
    have hne := norm_pos_iff.mp (hc.symm ▸ zero_lt_one : 0 < ‖B.i c‖)
    rw [map_sub, t.eval, eval₂_mul, eval₂_C, map_inv₀, ← one_mul (B.σ (F t)),
        ← inv_mul_cancel₀ hne, mul_assoc, ← mul_sub, norm_mul, norm_inv, hc, inv_one, one_mul]
    exact this
  | @step a P ha _ ih =>
    obtain ⟨t,ht⟩ := Test.exists_eq (Y := Y) ha
    have h0 : ‖B.i (R.eval a)‖ ≤ ε := by
      have r := t.finite ht R
      have p := t.finite ht ((X-C a)*P)
      have m := p.1.coeff_mul_add (hf t a ht)
      rw [add_zero, p.2, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_mul] at m
      have := (B.gauss.norm_le_iff
        ((t.bounded R).sub ((t.bounded _).mul (hb t) B.ultra))).mp (h t) 0
      rw [HahnSeries.coeff_sub, r.2, m, sub_zero, ← B.gauss.norm_C] at this
      exact this
    obtain ⟨R',hR⟩ : X-C a ∣ R - C (R.eval a) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot,eval_sub])
    refine ih R' (fun u => ?_)
    have unit : ‖B.σ (u.sub (X-C a))‖ = 1 := by
      have hs : ‖B.i a‖ ≤ 1 := ha.small
      rw [u.eval, eval₂_sub, eval₂_X, eval₂_C, gauss_linear u.gauss, max_eq_left hs]
    rw [← one_mul ‖_‖, ← unit, ← norm_mul, ← map_mul, mul_sub, ← map_mul, ← hR,
      ← mul_assoc, ← map_mul, map_sub (u.sub), sub_right_comm, map_sub]
    refine (norm_sub_le_max ..).trans (max_le (h u) ?_)
    rwa [u.eval, eval₂_C]

theorem glue (F : Test B Y → k⸨X⸩)
    (hb : ∀ t, LaurentBounded B.v (F t))
    (hf : ∀ t a, t.z = some a → HasOrder (F t) 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P R : k[X], Comb L B.i P ∧
      ∀ t, ‖B.σ (t.sub R - t.sub P * F t)‖ ≤ ε) :
    ∃ Q : k[X], ∀ t, t.sub Q = F t := by
  obtain ⟨t,ht⟩ := Test.exists_eq (Y := Y) B.good.clean_none
  let c (n : ℕ) := (F t).coeff (-(n:ℤ) * t.e)
  let N := (-(F t).order).toNat + 1
  let Q := PowerSeries.trunc N (PowerSeries.mk c)
  have hq (n : ℕ) : Q.coeff n = c n := by
    rw [PowerSeries.coeff_trunc]
    split
    · rw [PowerSeries.coeff_mk]
    · refine (HahnSeries.coeff_eq_zero_of_lt_order ?_).symm
      have hlo : (n:ℤ) ≤ n * (t.e:ℤ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast t.e.pos)
      rw [neg_mul]
      omega
  refine ⟨Q, fun u => B.σ.injective (sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_forall_pos_le_add (fun ε hε => ?_))))⟩
  rw [zero_add]
  obtain ⟨P,R,hp,hr⟩ := h ε hε
  obtain ⟨S,hs⟩ := divide F hb hf hp R hr
  refine approx_le (B.σ (u.sub S)) ?_ (by rw [← map_sub]; exact hs u)
  rw [norm_sub_rev, ← map_sub, ← map_sub, u.eval, u.gauss.norm_eval_le_iff]
  intro n
  have := (B.gauss.norm_le_iff ((t.bounded S).sub (hb t))).mp (hs t) (-(n:ℤ)*t.e)
  rw [HahnSeries.coeff_sub, t.infinite ht, ← B.gauss.norm_C] at this
  rw [coeff_sub, hq]
  exact this

end OAI.NumberTheory.Transcendence.Exponential.RR.K
