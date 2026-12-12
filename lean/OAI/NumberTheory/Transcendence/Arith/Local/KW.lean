module

public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def
import OAI.NumberTheory.Transcendence.Arith.ArchCyc
import OAI.NumberTheory.Transcendence.Arith.Local.Wild
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import Mathlib.GroupTheory.Sylow

/-!
# An elementary 2-primary Kronecker–Weber theorem

And the continuous additive characters of G_ℚ with values in ℚ₂.
The main device is to test characters on:
* one element of inertia `gen` for each odd prime p, moving the
  leading term of √p and mapping to a generator under mod-p cyclotomic;
* complex conjugation;
* any element `five` mapping to 5 under 2-adic cyclotomic.

Outline of the proof:

* This test detects every quadratic extension: complex conjugation
  takes care of the sign of the radicand, odd primes occurring just
  once are detected by `gen` via leading terms, and √2 by `five`.
* Thus detects finite 2-group quotients (`detect`).
* Every additive ℚ₂-character kills the odd `gen` (by the tame
  conjugation relation) and complex conjugation. Thus its norm is
  maximal at `five` by `detect`, proving `KW.proportional`; in
  particular this gives an integral log-cyclotomic character sending
  `five` to one.
* Given a finite abelian 2-group quotient, we need to kill the
  cyclotomic kernel. By finite ramification, the map kills almost all
  odd `gen`. Correct to kill the rest one at a time, using mod-p
  cyclotomic: `gen` maps to a generator, its image in the quotient
  has order dividing p−1 by tame conjugation, and mod-p cyclotomic
  kills the other odd `gen`. Then correct similarly at complex
  conjugation (mod-4), then `five` (reduced integral log character).
  The corrected map kills all test elements, so use `detect`.

No class field theory is needed.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter Multiplicative
open scoped Topology

namespace KW

/-! ### Generators -/

/-- We index the odd primes separately. -/
abbrev OddPrime := {p : Nat.Primes // (p : ℕ) ≠ 2}

variable (P : OddPrime)
local notation "p" => (P.val : ℕ)

private def i : qbar →+* Qpbar p := Classical.arbitrary _

private theorem exists_gen :
    ∃ g : inertia p,
      fundamental p 2 g ≠ 1 ∧
      ∀ x, x ∈ Subgroup.zpowers (modCyc p (resQ (i P) g)) := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨g₀, hg₀, he⟩ := modCyc_inertia_prime_surjective (i P) z
  let g : inertia p := ⟨_, hg₀⟩
  obtain h | h := ne_or_eq (fundamental p 2 g) 1
  · exact ⟨g, h, he.symm ▸ hz⟩
  have hp : ¬ p ∣ 2 :=
    (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).not.mpr P.prop
  obtain ⟨u, hu⟩ := fundamental_primitive hp
  obtain ⟨n, hn⟩ := hz (modCyc p (resQ (i P) u))
  let ρ := (modCyc p).comp ((resQ (i P)).comp (inertia p).subtype)
  change z ^ n = ρ u at hn
  change ρ g = z at he
  refine ⟨u / g ^ n * g, ?_, ?_⟩
  · rw [map_mul, map_div, map_zpow, h, one_zpow, div_one, mul_one]
    exact hu.ne_one (by decide)
  · change ∀ x, x ∈ Subgroup.zpowers (ρ (u / g ^ n * g))
    rw [map_mul, map_div, map_zpow, he, hn, div_self', one_mul]
    exact hz

private def gp : inertia p := (exists_gen P).choose
private def gen : GQ := resQ (i P) (gp P)

private theorem exists_cyc_five : ∃ g, (cycQ 2 g).val = 5 := by
  have h : IsUnit ((5 : ℕ) : ℤ_[2]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  obtain ⟨g, hg⟩ := cycQ_surjective 2 h.unit
  exact ⟨g, by rw [hg, h.unit_spec]; norm_num⟩

private def five : GQ := exists_cyc_five.choose
private theorem cyc_five : (cycQ 2 five).val = 5 := exists_cyc_five.choose_spec

private theorem gen_modCyc {n : ℕ} (h : ¬ p ∣ n) :
    modCyc n (gen P) = 1 :=
  modCyc_inertia _ (gp P).prop h

/-! ### Detecting square roots -/

private theorem odd_sq (x : qbar) (hx : x ≠ 0) (m : ℕ)
    (he : x ^ 2 = p * (m : qbar)) (hg : gen P x = x) :
    p ∣ m := by
  by_contra h
  obtain ⟨w, hw⟩ := exists_tame_radical p (by decide : 2 ≠ 0)
  have hm : ‖(m : Qpbar p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qpbar p)), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (P.val.prop.coprime_iff_not_dvd.mpr h)
  let v := Units.mk0 (i P x) ((map_ne_zero _).mpr hx)
  have hn : ‖w.val‖ = ‖v.val‖ := by
    change ‖w.val‖ = ‖i P x‖
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0),
      ← norm_pow, ← norm_pow, hw, ← map_pow, he, map_mul, map_natCast, map_natCast,
      norm_mul, hm, mul_one]
  have e : (gp P).val v = v.val :=
    (resQ_apply (i P) (gp P) x).symm.trans (congrArg (i P) hg)
  have he' : tameRatio v (gp P) = 1 := Subtype.ext (by
    rw [tameRatio_coe, e, div_self v.ne_zero]; rfl)
  apply (exists_gen P).choose_spec.1
  change fundamental p 2 (gp P) = 1
  rw [fundamental_eq (by decide) hw, tameCharacter_eq hn]
  exact Units.ext (by rw [tameCharacter_coe, he', map_one, Units.val_one])

private theorem five_sqrt (x : qbar) (hx : x ^ 2 = 2) : five x = -x := by
  let z := tateRoot 8
  have hz : IsPrimitiveRoot z 8 := isPrimitiveRoot_tateRoot 8
  have h4 : z ^ 4 = -1 :=
    (sq_eq_one_iff.mp ((pow_mul ..).symm.trans hz.pow_eq_one)).resolve_left
      (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have e : five z = -z := by
    rw [cycQ_spec 2 five (n := 3) hz.pow_eq_one, cyc_five, map_ofNat,
      show (5 : ZMod (2^3)).val = 4 + 1 by decide, pow_succ, h4, neg_one_mul]
  have h : x ^ 2 = (z - z ^ 3) ^ 2 := by
    rw [hx]
    linear_combination (2 - z ^ 2) * h4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl <;>
    simp only [map_neg, map_sub, map_pow, e] <;> ring

private theorem detect_nat (g : GQ) (x : qbar) (n : ℕ)
    (hx : x ^ 2 = n) (h : ∀ P, gen P x = x) (hf : five x = x) :
    g x = x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
  obtain rfl | hx0 := eq_or_ne x 0
  · exact map_zero _
  obtain rfl | h1 := eq_or_ne n 1
  · rw [Nat.cast_one, sq_eq_one_iff] at hx
    rcases hx with rfl|rfl <;> simp
  have h2 : n ≠ 2 := by
    rintro rfl
    rw [Nat.cast_ofNat] at hx
    exact hx0 (neg_eq_self.mp ((five_sqrt _ hx).symm.trans hf))
  have odd (q m : ℕ) (hq : q.Prime) (he : n = q * m) (hne : q ≠ 2) :
      q ∣ m :=
    odd_sq ⟨⟨q, hq⟩, hne⟩ x hx0 m (by rw [hx, he, Nat.cast_mul]) (h _)
  obtain ⟨q, hq, m, he⟩ : ∃ q, q.Prime ∧ q ^ 2 ∣ n := by
    have H (q m : ℕ) (hq : q.Prime) (he : n = q * m) (hne : q ≠ 2) :
        ∃ q, q.Prime ∧ q ^ 2 ∣ n :=
      ⟨q, hq, by rw [he, sq]; exact mul_dvd_mul_left q (odd q m hq he hne)⟩
    obtain ⟨q, hq, r, he⟩ := Nat.exists_prime_and_dvd h1
    obtain hn | rfl := ne_or_eq q 2
    · exact H q r hq he hn
    obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
    obtain hn | rfl := ne_or_eq q 2
    · exact H q (2*m) hq (he.trans (mul_left_comm ..)) hn
    · exact ⟨2, hq, m, he.trans (mul_assoc ..).symm⟩
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => hx0 (by simpa [he, h0] using hx)
  have hlt : m < n := by
    rw [he]
    exact lt_mul_of_one_lt_left hm (one_lt_pow₀ hq.one_lt (by decide))
  have ne : (q : qbar) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have e := ih m hlt (x/q)
    (by rw [div_pow, hx, he, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ne)])
    (fun P => by rw [map_div₀, map_natCast, h])
    (by rw [map_div₀, map_natCast, hf])
  rw [map_div₀, map_natCast] at e
  exact (div_left_inj' ne).mp e

private theorem detect_rat (g : GQ) (x : qbar) (h2 : ∀ σ : GQ, σ (x ^ 2) = x ^ 2)
    (hc : conjQ x = x) (h : ∀ P, gen P x = x) (hf : five x = x) :
    g x = x := by
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h2
  rw [eq_ratCast] at hr
  have hr0 : 0 ≤ r := by
    have e : (r : ℂ) = Complex.normSq x := by
      rw [← Complex.mul_conj, ← coe_conjQ, hc]
      simpa [sq] using congrArg qbar.val hr
    have e' : (r : ℝ) = Complex.normSq x :=
      Complex.ofReal_injective (by simpa using e)
    exact_mod_cast (e'.symm ▸ Complex.normSq_nonneg x : (0 : ℝ) ≤ r)
  have he : (x * r.den) ^ 2 = ((r.num.toNat * r.den : ℕ) : qbar) := by
    rw [mul_pow, ← hr, sq, ← mul_assoc]
    have e := congrArg (fun r : ℚ => (r : qbar)) (Rat.mul_den_eq_num r)
    push_cast at e
    rw [e, Nat.cast_mul, ← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)]
  have H := detect_nat g _ _ he (fun P => by rw [map_mul, h, map_natCast])
    (by rw [map_mul, hf, map_natCast])
  rw [map_mul, map_natCast] at H
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr r.den_nz) H

private theorem detect_index_two (H : Subgroup GQ) (hop : IsOpen (H : Set GQ))
    (hc : conjQ ∈ H) (h : ∀ P, gen P ∈ H) (hf : five ∈ H)
    (h2 : H.index = 2) : False := by
  have hne : H ≠ ⊤ := fun e => by simp [e] at h2
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra! hh
    exact hne (top_unique fun x _ => hh x)
  apply hg
  have e : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hop⟩
  rw [← e, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hn (σ : GQ) (hn : σ ∉ H) : σ x = g x := by
    have hm : g⁻¹ * σ ∈ H := by
      rw [Subgroup.mul_mem_iff_of_index_two h2, Subgroup.inv_mem_iff]
      exact iff_of_false hg hn
    calc
      σ x = g ((g⁻¹ * σ) x) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
      _ = _ := congrArg g (hx _ hm)
  let y := x - g x
  have pos (σ : GQ) (hm : σ ∈ H) : σ y = y := by
    unfold y
    rw [map_sub, hx σ hm, ← AlgEquiv.mul_apply, hn]
    exact fun he => hg (((Subgroup.mul_mem_iff_of_index_two h2).mp he).mp hm)
  have neg (σ : GQ) (hm : σ ∉ H) : σ y = -y := by
    have he : σ * g ∈ H := (Subgroup.mul_mem_iff_of_index_two h2).mpr (iff_of_false hm hg)
    unfold y
    rw [map_sub, hn σ hm, ← AlgEquiv.mul_apply, hx _ he, neg_sub]
  have hy (σ : GQ) : σ (y ^ 2) = y ^ 2 := by
    by_cases hm : σ ∈ H
    · rw [map_pow, pos σ hm]
    · rw [map_pow, neg σ hm, neg_sq]
  have e' := detect_rat g y hy (pos _ hc) (fun P => pos _ (h P)) (pos _ hf)
  exact (sub_eq_zero.mp (neg_eq_self.mp ((neg g hg).symm.trans e'))).symm

private theorem detect (H : Subgroup GQ) [H.Normal] (hop : IsOpen (H : Set GQ))
    (hexp : ∀ g, ∃ n : ℕ, g ^ (2 ^ n : ℕ) ∈ H)
    (hc : conjQ ∈ H) (h : ∀ P, gen P ∈ H) (hf : five ∈ H) :
    H = ⊤ := by
  let q := QuotientGroup.mk' H
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective H
  have : Finite (GQ ⧸ H) := H.quotient_finite_of_isOpen hop
  have hp : IsPGroup 2 (GQ ⧸ H) := by
    rintro x
    obtain ⟨g, rfl⟩ := surj x
    obtain ⟨n, hn⟩ := hexp g
    exact ⟨n, (map_pow ..).symm.trans ((QuotientGroup.eq_one_iff _).mpr hn)⟩
  obtain ⟨_ | n, hn⟩ := IsPGroup.iff_card.mp hp
  · exact Subgroup.index_eq_one.mp (hn.trans (pow_zero _))
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (n := n) 2
    (hn.symm ▸ pow_dvd_pow 2 (Nat.le_succ n) : _ ∣ Nat.card (GQ ⧸ H))
  have le : H ≤ K.comap q := fun x hx => by
    have : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    rw [Subgroup.mem_comap, this]
    exact K.one_mem
  exfalso
  refine detect_index_two (K.comap q) ?_ (le hc) (fun P => le (h P)) (le hf) ?_
  · exact Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (hop.mem_nhds H.one_mem) le)
  · rw [K.index_comap_of_surjective surj]
    apply mul_left_cancel₀ (show Nat.card K ≠ 0 by rw [hK]; positivity)
    rw [K.card_mul_index, hK, hn, pow_succ]

/-! ### Continuous additive characters -/

private abbrev AddChar := GQ →* Multiplicative ℚ_[2]

private theorem add_conj (f : AddChar) : f conjQ = 1 :=
  (pow_eq_one_iff.mp (show f conjQ ^ 2 = 1 by rw [sq, ← map_mul, conjQ_mul_self, map_one])).resolve_right
    (by decide)

private theorem add_gen (f : AddChar) (hf : Continuous f) : f (gen P) = 1 := by
  obtain ⟨_, hg⟩ := exists_geoFrob p
  have hw : wild p ≤ (f.comp (resQ (i P))).ker := fun x hx =>
    additive_eq_one_of_tendsto_pow (Ne.symm P.prop) (f.comp (resQ (i P)))
      (hf.comp (continuous_resQ _)) x (tendsto_wild_pow hx)
  have e := hg.tame_pow P.val.prop.pos _ hw _ (gp P).prop
  exact (pow_eq_one_iff.mp e).resolve_right (Nat.sub_pos_of_lt P.val.prop.one_lt).ne'

private theorem add_norm_le (f : AddChar) (hf : Continuous f) (g : GQ) :
    ‖toAdd (f g)‖ ≤ ‖toAdd (f five)‖ := by
  by_contra! h
  let r := ‖toAdd (f g)‖
  have hr : 0 < r := (norm_nonneg _).trans_lt h
  let B : Subgroup (Multiplicative ℚ_[2]) :=
    { carrier := {x | ‖toAdd x‖ < r}
      one_mem' := by simpa
      mul_mem' := fun ha hb =>
        (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ha hb)
      inv_mem' := by simp }
  have he : B.comap f = ⊤ := by
    refine detect _ ?_ ?_ ?_ ?_ h
    · exact isOpen_lt (show Continuous (fun x => toAdd (f x)) from hf).norm continuous_const
    · intro x
      have H := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖((2 : ℕ) : ℚ_[2])‖ < 1 from Padic.norm_p_lt_one)).mul_const (toAdd (f x))
      rw [zero_mul] at H
      obtain ⟨n, hn⟩ := (H.eventually (Metric.ball_mem_nhds _ hr)).exists
      refine ⟨n, ?_⟩
      change ‖toAdd (f _)‖ < _
      rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
      exact mem_ball_zero_iff.mp hn
    · rw [Subgroup.mem_comap, add_conj]
      exact B.one_mem
    · intro P
      rw [Subgroup.mem_comap, add_gen P f hf]
      exact B.one_mem
  exact lt_irrefl r (show g ∈ B.comap f from he.symm ▸ Subgroup.mem_top _)

end KW

public section

variable (p : ℕ) [Fact p.Prime]

def logUnits : ℚ_[p]ˣ →* Multiplicative ℚ_[p] :=
  MonoidHom.mk' (fun x => ofAdd (Padic.log x)) fun x y =>
    congrArg ofAdd (Padic.log_mul x.ne_zero y.ne_zero)

theorem logUnits_apply (x : ℚ_[p]ˣ) :
    toAdd (logUnits p x) = Padic.log x := by rfl

theorem continuous_logUnits : Continuous (logUnits p) := by
  change Continuous (fun x : ℚ_[p]ˣ => Padic.log (x : ℚ_[p]))
  exact continuous_iff_continuousAt.mpr fun x =>
    (PadicComplex.LogTheory.continuousAt_log (Padic.isLog _) x.ne_zero).comp
      Units.continuous_val.continuousAt

def logIntUnits : ℤ_[p]ˣ →* Multiplicative ℚ_[p] :=
  MonoidHom.mk' (fun x => ofAdd (Padic.log (x : ℤ_[p]))) fun x y =>
    congrArg ofAdd (Padic.log_mul (PadicInt.coe_ne_zero.mpr x.ne_zero)
      (PadicInt.coe_ne_zero.mpr y.ne_zero))

theorem logIntUnits_apply (x : ℤ_[p]ˣ) :
    toAdd (logIntUnits p x) = Padic.log (x : ℤ_[p]) := by rfl

theorem continuous_logIntUnits : Continuous (logIntUnits p) := by
  change Continuous (fun x : ℤ_[p]ˣ => Padic.log ((x : ℤ_[p]) : ℚ_[p]))
  have h : Continuous (fun x : ℤ_[p]ˣ => ((x : ℤ_[p]) : ℚ_[p])) :=
    (show Continuous ((↑) : ℤ_[p] → ℚ_[p]) from continuous_subtype_val).comp
      (show Continuous (fun x : ℤ_[p]ˣ => (x : ℤ_[p])) from Units.continuous_val)
  exact continuous_iff_continuousAt.mpr fun x =>
    (PadicComplex.LogTheory.continuousAt_log (Padic.isLog _)
      (PadicInt.coe_ne_zero.mpr x.ne_zero)).comp (f := fun x : ℤ_[p]ˣ => ((x : ℤ_[p]) : ℚ_[p])) h.continuousAt

end

namespace KW

private def L : AddChar := (logIntUnits 2).comp (cycQ 2)

private theorem cont_L : Continuous L :=
  (continuous_logIntUnits 2).comp (continuous_cycQ 2)

private theorem L_five : toAdd (L five) ≠ 0 := by
  have h : ‖(5 : ℚ_[2]) - 1‖ < PadicComplex.expRadius 2 := by
    apply lt_of_lt_of_le _ (PadicComplex.inv_p_le_expRadius 2)
    rw [show (5 : ℚ_[2]) - 1 = ((2 : ℕ) : ℚ_[2]) ^ 2 by norm_num, norm_pow, Padic.norm_p]
    norm_num
  rw [L, MonoidHom.comp_apply, logIntUnits_apply, cyc_five,
    show ((5 : ℤ_[2]) : ℚ_[2]) = 5 by exact PadicInt.coe_natCast _, ← norm_ne_zero_iff,
    PadicComplex.LogTheory.norm_log (Padic.isLog _) h, norm_ne_zero_iff]
  norm_num

/-- Continuous additive characters with values in ℚ₂ are proportional to the
logarithm of the cyclotomic character. -/
public theorem proportional (f : GQ →* Multiplicative ℚ_[2]) (hf : Continuous f) :
    ∃ a : ℚ_[2], ∀ g, toAdd (f g) = a * Padic.log ((cycQ 2 g : ℤ_[2]) : ℚ_[2]) := by
  let a := toAdd (f five) / toAdd (L five)
  let d (g) := toAdd (f g) - a * toAdd (L g)
  let ψ : AddChar := MonoidHom.mk' (fun g => ofAdd (d g)) fun g h => by
    rw [← ofAdd_add]
    simp only [d, map_mul, toAdd_mul, mul_add]
    congr 1
    abel
  have hc : Continuous ψ := by
    change Continuous d
    exact (show Continuous (fun g => toAdd (f g)) from hf).sub
      (continuous_const.mul (show Continuous (fun g => toAdd (L g)) from cont_L))
  refine ⟨a, fun g => sub_eq_zero.mp ?_⟩
  have h : ‖d g‖ ≤ ‖d five‖ := add_norm_le ψ hc g
  rw [show d five = 0 by dsimp only [d, a]; rw [div_mul_cancel₀ _ L_five, sub_self], norm_zero] at h
  rw [← logIntUnits_apply]
  exact norm_le_zero_iff.mp h

/-! ### Killing one generator by a cyclic character -/

variable {A : Type*} [CommGroup A]

private theorem kill {C : Type*} [Group C] {f : GQ →* A} (hf : IsLocallyConstant f)
    (c : GQ →* C) (hc : IsLocallyConstant c) (g : GQ)
    (hg : ∀ y, y ∈ Subgroup.zpowers (c g))
    (hpow : f g ^ Nat.card C = 1) :
    ∃ f' : GQ →* A, IsLocallyConstant f' ∧ f' g = 1 ∧
      ∀ x, c x = 1 → f' x = f x := by
  have hd : orderOf (f g) ∣ orderOf (c g) :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).symm ▸ orderOf_dvd_of_pow_eq_one hpow
  let φ := monoidHomOfForallMemZpowers hg hd
  refine ⟨f / φ.comp c, hf.div (hc.comp φ), ?_, ?_⟩
  · rw [MonoidHom.div_apply, MonoidHom.comp_apply,
      monoidHomOfForallMemZpowers_apply_gen, div_self']
  · intro x hx
    rw [MonoidHom.div_apply, MonoidHom.comp_apply, hx, map_one, div_one]

/-- The ℤ₂-quotient normalized at `five`. -/
private def lambda (g : GQ) : ℤ_[2] :=
  ⟨toAdd (L g) / toAdd (L five), by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr L_five)).mpr (add_norm_le L cont_L g)⟩

variable {n : ℕ} (hexp : ∀ x : A, x ^ (2 ^ n : ℕ) = 1)
  {τ : GQ} (hτ : τ ∈ cycHat.ker)
include hexp hτ

set_option backward.isDefEq.respectTransparency false in
private theorem kill_five {f : GQ →* A} (hf : IsLocallyConstant f)
    (hc : f conjQ = 1) (hg : ∀ P, f (gen P) = 1) :
    f τ = 1 := by
  have hm (x y : GQ) : lambda (x * y) = lambda x + lambda y := Subtype.ext (by
    simp [lambda, add_div])
  let c : GQ →* Multiplicative (ZMod (2 ^ n)) :=
    MonoidHom.mk' (fun x => ofAdd (PadicInt.toZModPow n (lambda x)))
      fun x y => by rw [hm, map_add, ofAdd_add]
  have cc : IsLocallyConstant c := by
    have cl : Continuous lambda :=
      ((show Continuous (fun x => toAdd (L x)) from cont_L).div_const _).subtype_mk _
    change IsLocallyConstant (fun x => PadicInt.toZModPow n (lambda x))
    exact (IsLocallyConstant.iff_continuous _).mpr ((PadicInt.continuous_toZModPow n).comp cl)
  have gen' (x) : x ∈ Subgroup.zpowers (c five) := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (toAdd x)
    refine ⟨z, toAdd.injective ?_⟩
    have he : lambda five = 1 := Subtype.ext (div_self L_five)
    rw [toAdd_zpow]
    change z • PadicInt.toZModPow n (lambda _) = _
    rw [he, map_one, zsmul_one, hz]
  obtain ⟨f', hf', h5, he⟩ := kill hf c cc five gen' (by
    rw [Nat.card_congr toAdd, Nat.card_eq_fintype_card, ZMod.card]; exact hexp _)
  have e (x) (hx : L x = 1) : f' x = f x := by
    apply he
    have : lambda x = 0 := Subtype.ext (by simp [lambda, hx])
    exact congrArg ofAdd (show PadicInt.toZModPow n (lambda x) = 0 by rw [this, map_zero])
  have eq : f'.ker = ⊤ :=
    detect _ (hf' {1}) (fun x => ⟨n, (map_pow ..).trans (hexp _)⟩)
      ((e _ (add_conj L)).trans hc)
      (fun P => (e _ (add_gen P L cont_L)).trans (hg P)) h5
  have h : cycQ 2 τ = 1 := ker_cycHat_le_cycQ 2 hτ
  rw [← e τ (by rw [L, MonoidHom.comp_apply, h, map_one]),
    ← MonoidHom.mem_ker, eq]
  exact Subgroup.mem_top _

private theorem kill_conj {f : GQ →* A} (hf : IsLocallyConstant f)
    (hg : ∀ P, f (gen P) = 1) :
    f τ = 1 := by
  have card : Nat.card (ZMod 4)ˣ = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  obtain ⟨f', hf', hc, he⟩ := kill hf (modCyc 4) (isLocallyConstant_modCyc _) conjQ
    (fun x => by
      rw [modCyc_conjQ, zpowers_eq_top_of_prime_card card (by decide)]
      exact Subgroup.mem_top x)
    (by rw [card, sq, ← map_mul, conjQ_mul_self, map_one])
  rw [← he τ (ker_cycHat_le_modCyc 4 hτ)]
  refine kill_five hexp hτ hf' hc fun P => ?_
  rw [he _ (gen_modCyc P ?_), hg]
  exact fun h => P.prop ((Nat.prime_dvd_prime_iff_eq P.val.prop Nat.prime_two).mp
    (P.val.prop.dvd_of_dvd_pow (show _ ∣ 2 ^ 2 from h)))

private theorem kill_odd (s : Finset OddPrime) (f : GQ →* A)
    (hf : IsLocallyConstant f) (hg : ∀ P ∉ s, f (gen P) = 1) :
    f τ = 1 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact kill_conj hexp hτ hf fun P => hg P (by simp)
  | @insert P s _ ih =>
    let p : ℕ := P.val
    have hp : p.Prime := P.val.prop
    have : Fact p.Prime := ⟨hp⟩
    let F := f.comp (resQ (i P))
    obtain ⟨_, hfr⟩ := exists_geoFrob p
    have hw : wild p ≤ F.ker :=
      wild_le_ker_of_exponent F ((hf {1}).preimage (continuous_resQ _)) (fun x => hexp _)
        (((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm P.prop)).pow_left n)
    obtain ⟨f', hf', hP, he⟩ := kill hf (modCyc p) (isLocallyConstant_modCyc _) (gen P)
      (exists_gen P).choose_spec.2 (by
        rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
        exact hfr.tame_pow hp.pos F hw _ (gp P).prop)
    rw [← he τ (ker_cycHat_le_modCyc _ hτ)]
    refine ih _ hf' fun Q hQ => ?_
    obtain rfl | hne := eq_or_ne Q P
    · exact hP
    rw [he _ (gen_modCyc Q ?_), hg Q (by simp [hne, hQ])]
    exact (Nat.prime_dvd_prime_iff_eq Q.val.prop hp).not.mpr fun h => hne (Subtype.ext (Subtype.ext h))

private theorem finish (f : GQ →* A) (hf : IsLocallyConstant f) :
    f τ = 1 := by
  have hop : IsOpen (f.ker : Set GQ) := hf {1}
  have H := eventually_resQ_mem (hop.mem_nhds f.ker.one_mem)
  have he : ∀ᶠ P in cofinite, f (gen P) = 1 :=
    (Subtype.val_injective.tendsto_cofinite.eventually H).mono
      fun P h => h (i P) _ (gp P).prop
  exact kill_odd hexp hτ (eventually_cofinite.mp he).toFinset f hf fun P hP => by
    simpa using hP

end KW

public theorem KWTwo.assemblyStep : KWTwo where
  kernel H op comm n ex := by
    have : H.Normal := ⟨fun x hx g => by
      simpa using H.mul_mem (comm g x) hx⟩
    let f := QuotientGroup.mk' H
    have surj := QuotientGroup.mk'_surjective H
    have c (x y : GQ ⧸ H) : x * y = y * x := by
      obtain ⟨x, rfl⟩ := surj x
      obtain ⟨y, rfl⟩ := surj y
      rw [← map_mul, ← map_mul, ← div_eq_one, ← map_div]
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
      exact comm x y
    let : CommGroup (GQ ⧸ H) := { (inferInstance : Group _) with mul_comm := c }
    have := QuotientGroup.discreteTopology op
    apply (ker_cycHat_le_iff op).mp
    intro τ hτ
    apply (QuotientGroup.eq_one_iff _).mp
    refine KW.finish (n := n) ?_ hτ f ((IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk)
    intro x
    obtain ⟨x, rfl⟩ := surj x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (ex x)

end OAI.NumberTheory.Transcendence.Arith.Local
