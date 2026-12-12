module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaTorus
public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpecial

/-!
# Beta values as CM eigenperiods

Choose the cyclotomic field of a common denominator. Use the action on
roots of unity to prescribe the CM type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex NumberField Set

namespace Beta

variable {E : Type} [Field E] [NumberField E]
    {m : ℕ} [NeZero m] {ζ : E} (hz : IsPrimitiveRoot ζ m)
    (x : E →+* ℂ)

theorem cisQ_neg (r : ℚ) : cisQ (-r) = (cisQ r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cisQ_add,neg_add_cancel,cisQ_zero])

theorem cycFrac_neg {g : GQ} (r : ℚ) :
    cisQ (cycFrac g (-r)) = cisQ (-(cycFrac g r)) := by
  rw [cisQ_cycFrac,cisQ_neg,cisQ_neg,map_inv₀,cisQ_cycFrac]

include hz in
theorem power {r : ℚ} (hd : r.den ∣ m) :
    ∃ k : ℕ, ∀ g : GQ, (actEmb g x ζ)^k = (cisQ (cycFrac g r) : ℂ) := by
  have hr : (cisQ r : ℂ)^m = 1 := by
    obtain ⟨l,rfl⟩ := hd
    rw [pow_mul,coe_cisQ,(isPrimitiveRoot_exp_rat r).pow_eq_one,one_pow]
  obtain ⟨k,-,h⟩ := (hz.map_of_injective x.injective).eq_pow_of_pow_eq_one hr
  have h' : (toQbar x ζ)^k = cisQ r := Subtype.ext h
  refine ⟨k, fun g => ?_⟩
  rw [cisQ_cycFrac, ← h', map_pow]
  rfl

theorem gammaLabel_pair {r : ℚ} (hr : r ∈ Ioo 0 1) (g : GQ) :
    gammaLabel r (GammaGal.conj * g) + gammaLabel r g = 1 := by
  have h : cycFrac (GammaGal.conj * g) r = cycFrac GammaGal.conj (cycFrac g r) :=
    cycFrac_eq _ (cycFrac_mem ..) (by rw [cisQ_cycFrac,cisQ_cycFrac]; rfl)
  have hf := Int.fract_eq_self.mpr (cycFrac_mem g r)
  rw [gammaLabel,gammaLabel,h,cycFrac_conj,Int.fract_neg, hf]
  · ring
  · rw [hf]
    exact (cycFrac_pos g (rat_fract_ne_zero hr)).ne'

include hz in
theorem eigen [IsCMField E] [CMModel] [AGp.ExpTheory] {r s : ℚ}
    (dr : r.den ∣ m) (ds : s.den ∣ m)
    (hr : 0 < r) (hs : 0 < s) (h : r+s < 1) :
    ∃ D : CMData E, D.Eigenperiod x (betaQ r s) ∧ D.label x = betaLabel r s := by
  have hr' : r ∈ Ioo 0 1 := ⟨hr, by linarith⟩
  have hs' : s ∈ Ioo 0 1 := ⟨hs, by linarith⟩
  choose f hf using surjective_actEmb x
  change ∀ y, actEmb (f y) x = y at hf
  let v y := cycFrac (f y) r + cycFrac (f y) s
  have hc {a : ℚ} (ha : a.den ∣ m) (g) :
      cycFrac (f (actEmb g x)) a = cycFrac g a := by
    apply cycFrac_eq _ (cycFrac_mem ..)
    obtain ⟨k,hk⟩ := power hz x ha
    rw [← cisQ_cycFrac]
    exact Subtype.ext (by rw [← hk, ← hk, hf])
  have hv (g) : v (actEmb g x) = cycFrac g r + cycFrac g s := by
    simp only [v,hc dr,hc ds]
  have ht (y) : v (star y) < 1 ↔ ¬ v y < 1 := by
    obtain ⟨g,rfl⟩ := surjective_actEmb x y
    have e : actEmb (GammaGal.conj * g) x = star (actEmb g x) := by
      rw [actEmb_mul]
      ext
      rw [actEmb_apply, GammaGal.coe_conj]; rfl
    rw [← e,hv,hv]
    have ha := gammaLabel_add g r s
    have hb := gammaLabel_add (GammaGal.conj * g) r s
    split_ifs at ha hb <;> try tauto
    all_goals exfalso; linarith [gammaLabel_pair hr' g, gammaLabel_pair hs' g,
      gammaLabel_pair (show r+s ∈ Ioo 0 1 from ⟨by linarith,h⟩) g]
  let t : CMType E := ⟨{y | v y < 1}, ht⟩
  let p : t → Params := fun y =>
    ⟨cycFrac (f y) r, cycFrac (f y) s, cycFrac_pos _ (rat_fract_ne_zero hr'),
      cycFrac_pos _ (rat_fract_ne_zero hs'), y.property⟩
  have hR : Family.R p ∈ Submonoid.powers (fun x : t => x.val ζ) := by
    obtain ⟨k,hk⟩ := power hz x dr
    refine ⟨k, funext fun y => ?_⟩
    change y.val ζ ^ k = (cisQ (cycFrac (f y) r) : ℂ)
    rw [← hk, hf]
  have hS : Family.S p ∈ Submonoid.powers (fun x : t => x.val ζ) := by
    obtain ⟨k,hk⟩ := power hz x (show (-s).den ∣ m by simpa)
    refine ⟨k, funext fun y => ?_⟩
    change y.val ζ ^ k = (cisQ (-cycFrac (f y) s) : ℂ)
    rw [← cycFrac_neg, ← hk, hf]
  have ho : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, NeZero.pos m,hz.pow_eq_one⟩
  obtain ⟨D,hD,hp⟩ := eigenperiods t p ζ ho hR hS
  refine ⟨D, ?_, ?_⟩
  · have er : cycFrac (f x) r = r :=
      (hc dr 1).trans ((cycFrac_id r).trans (Int.fract_eq_self.mpr ⟨hr.le,hr'.2⟩))
    have es : cycFrac (f x) s = s :=
      (hc ds 1).trans ((cycFrac_id s).trans (Int.fract_eq_self.mpr ⟨hs.le,hs'.2⟩))
    have hx : x ∈ t := show v x < 1 by simpa [v,er,es]
    simpa only [p, Params.B, er,es] using hp ⟨x,hx⟩
  · funext g
    rw [D.label_apply]
    have he : D.Hol (actEmb g x) ↔ cycFrac g r + cycFrac g s < 1 := by
      rw [hD _, ← hv]
      rfl
    simp only [he,betaLabel]

end Beta

namespace EP

variable [CMModel] [AGp.ExpTheory]

theorem beta_period (m : ℕ) (hm : 2 < m) {r s : ℚ}
    (dr : r.den ∣ m) (ds : s.den ∣ m)
    (hr : 0 < r) (hs : 0 < s) (h : r+s < 1) :
    IsEigenperiod (betaQ r s) ∧
    (∀ L, IsLabel L → L (mclass (betaQ r s)) = betaLabel r s) ∧
    (Nat.totient m = 2 → EllipticPeriod (betaQ r s)) := by
  have : NeZero m := ⟨by omega⟩
  let E := IntermediateField.adjoin ℚ {cisQ (1/m)}
  have : IsCyclotomicExtension {m} ℚ E :=
    (cisQ_primitive m).intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := IsCyclotomicExtension.numberField {m} ℚ E
  have : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S := {m}) ⟨m,rfl,hm⟩
  obtain ⟨x⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨D,hp,hL⟩ := Beta.eigen (IsCyclotomicExtension.zeta_spec m ℚ E) x dr ds hr hs h
  refine ⟨hp.isEigenperiod, fun _ l => (l.eigenperiod hp).trans hL, fun ht => ?_⟩
  have hrk : Module.finrank ℚ E = Nat.totient m :=
    IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  rw [D.degree, ht] at hrk
  exact ⟨E, _, _, _, D, x, by omega, hp⟩

theorem BetaPeriod.assemblyStep : BetaPeriod := by
  intro x y hx hy h
  have hm : 2 < x.den*y.den*3 := by
    have : 0 < x.den*y.den := Nat.mul_pos x.den_pos y.den_pos
    omega
  obtain ⟨hp,hlabel,-⟩ := beta_period _ hm
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _) hx hy h
  refine ⟨hp, fun L hL g x' y' hx' hy' => ?_⟩
  rw [cyc_iff.mp hx', cyc_iff.mp hy']
  exact congrFun (hlabel L hL) g

theorem BetaElliptic.assemblyStep : BetaElliptic := by
  constructor
  · refine (beta_period 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.2 ?_
    exact Nat.totient_prime (by decide)
  · refine (beta_period 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.2 ?_
    exact Nat.totient_prime_pow Nat.prime_two (show 0 < 2 by decide)

end EP
end OAI.NumberTheory.Transcendence.Exponential
