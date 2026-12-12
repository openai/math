module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Growth
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL

/-!
# Petersson pairing and oldforms

Generalization of our Rankin work to general weight, using that work's
level-independent mean. Applications:
* Equivalence of the new-subspace condition with classical Petersson
  orthogonality. We also isolate a local version (`NewAt`).
* Conjugation formula for prime Hecke eigenvalues.
* A strict bound variant in weight two for use on modular symbols.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane MeasureTheory
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Rankin

/-! ### Pairing -/

/-- Petersson pairing using the normalized mean. -/
def pairing (k : ℤ) : (ℍ → ℂ) →ₗ⋆[ℂ] (ℍ → ℂ) →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂'ₛₗ _ _ (fun f g => symmetricMean (petersson k f g)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg
    funext z
    simp [petersson]
    ring

variable {k : ℤ} {f g : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}

theorem pairing_apply (k : ℤ) (f g : ℍ → ℂ) :
    pairing k f g = symmetricMean (petersson k f g) := rfl

theorem conj_pairing (k : ℤ) (f g : ℍ → ℂ) : conj (pairing k f g) = pairing k g f := by
  rw [pairing_apply, pairing_apply, ← symmetricMean_star]
  exact congrArg symmetricMean (funext fun _ => (petersson_symm ..).symm)

theorem pairing_symm_zero (h : pairing k f g = 0) : pairing k g f = 0 := by
  rw [← conj_pairing, h, map_zero]

theorem petersson_inv (hf : InvAt k Γ f) (hg : InvAt k Γ g) :
    ∀ γ ∈ Γ, ∀ z, petersson k f g (γ • z) = petersson k f g z := by
  intro γ hγ z
  rw [← petersson_slash_SL, hf γ hγ, hg γ hγ]

theorem petersson_c (hf : Global k f) (hg : Global k g) : Continuous (petersson k f g) :=
  petersson_continuous _ hf.holo.continuous hg.holo.continuous

theorem petersson_b (hf : Global k f) (hg : Global k g) :
    ∃ C, ∀ z, ‖petersson k f g z‖ ≤ C := by
  obtain ⟨N, hN, hf', hg'⟩ := hf.common₂ hg
  exact CuspFormClass.petersson_bounded_left k _ (hf.bundle hf') (hg.bundle hg')

theorem petersson_integrable (hf : Global k f) (hg : Global k g) (F : SiegelDomain Γ) :
    IntegrableOn (petersson k f g) F.carrier := by
  obtain ⟨C, hC⟩ := petersson_b hf hg
  exact IntegrableOn.of_bound F.finite (petersson_c hf hg).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

theorem pairing_integral [Γ.FiniteIndex] (hf : Global k f) (hg : Global k g)
    (hf' : InvAt k Γ f) (hg' : InvAt k Γ g) (F : SiegelDomain Γ) :
    pairing k f g = (∫ z in F.carrier, petersson k f g z) / volume.real F.carrier :=
  symmetricMean_spec Γ F _ (petersson_c hf hg) (petersson_b hf hg) (petersson_inv hf' hg')

open scoped ComplexOrder
theorem pairing_pos (hf : Global k f) (hne : f ≠ 0) : 0 < pairing k f f := by
  obtain ⟨N, hN, hf'⟩ := hf.inv
  refine symmetricMean_pos Γ(N) _ (petersson_c hf hf) (petersson_b hf hf)
    (petersson_inv hf' hf') ?_ ?_
  · intro z
    rw [petersson, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_zpow,
      ← Complex.ofReal_mul, Complex.zero_le_real]
    exact mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg z.im_pos.le _)
  · intro h
    apply hne
    funext z
    have e : (z.im : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by exact_mod_cast z.im_pos.ne')
    simpa [petersson, e] using congrFun h z

theorem pairing_definite (hf : Global k f) (h : pairing k f f = 0) : f = 0 := by
  by_contra hn
  exact (pairing_pos hf hn).ne' h

theorem pairing_slash (hf : Global k f) (hg : Global k g) {A : G} (hA : 0 < A.det.val) :
    pairing k (f ∣[k] A) (g ∣[k] A) = (A.det.val : ℂ)^(k-2) * pairing k f g := by
  obtain ⟨N, hN, hf', hg'⟩ := hf.common₂ hg
  have e : petersson k (f ∣[k] A) (g ∣[k] A) =
      (A.det.val : ℂ)^(k-2) • fun z => petersson k f g (toReal A • z) := by
    funext z
    rw [slash_rat, slash_rat, petersson_slash, abs_of_pos (toReal_pos hA), toReal_det,
      Complex.ofReal_ratCast, sigma_apply hA]
    rfl
  have inv : symmetricMean (fun z => petersson k f g (toReal A • z)) = pairing k f g :=
    symmetricMean_comp A Γ(N) _ (petersson_c hf hg) (petersson_b hf hg) (petersson_inv hf' hg')
  rw [pairing_apply, e, map_smul, inv, smul_eq_mul]

theorem pairing_slash_SL (hf : Global k f) (hg : Global k g) (γ : SL(2, ℤ)) :
    pairing k (f ∣[k] γ) (g ∣[k] γ) = pairing k f g := by
  rw [← slash_qsl, ← slash_qsl,
    pairing_slash hf hg (by rw [qsl_det]; exact one_pos), qsl_det,
    Rat.cast_one, one_zpow, one_mul]

theorem pairing_slash_U (hf : Global k f) (hg : Global k g) (x : ℚ) :
    pairing k (f ∣[k] Umat x) (g ∣[k] Umat x) = pairing k f g := by
  rw [pairing_slash hf hg (pos_U x), det_U, Rat.cast_one, one_zpow, one_mul]

/-- The residue-class projector is orthogonal. -/
theorem pairing_select (hf : Global k f) {c : ℕ → ℂ} (hc : HasQ 1 f c)
    {d : ℕ} [NeZero d] (r : ZMod d) :
    pairing k f (selectQ k r f) = pairing k (selectQ k r f) (selectQ k r f) := by
  let g := selectQ k r f
  have key (b : ZMod d) :
      pairing k g (ZMod.stdAddChar (-(r*b)) • f ∣[k] Umat (b.val/d)) = pairing k g f := by
    have h := pairing_slash_U (hf.select r) hf (b.val/d)
    rw [hc.select_shift k r b, LinearMap.map_smulₛₗ, LinearMap.smul_apply] at h
    rw [map_smul, AddChar.map_neg_eq_conj]
    exact h
  suffices e : pairing k g (selectQ k r f) = pairing k g f by
    rw [← conj_pairing k (selectQ k r f) f, ← e, conj_pairing]
  rw [selectQ, map_smul, map_sum]
  simp only [key]
  simp [inv_mul_cancel_left₀ (NeZero.ne (d : ℂ))]

namespace Weight

/-! ### Trace and degeneracy maps -/

variable {m N K : ℕ}

theorem TraceZero.orthogonal (h : TraceZero m K f) (hf : Global (wt m) f)
    (hg : Global (wt m) g) (hg' : InvAt (wt m) (Gamma1 K) g) :
    pairing (wt m) f g = 0 := by
  obtain ⟨r, hr, γ, hγ, h⟩ := h
  apply pairing_symm_zero
  have t (i) : pairing (wt m) g (f ∣[wt m] γ i) = pairing (wt m) g f := by
    simpa only [hg' _ (hγ i)] using pairing_slash_SL hg hf (γ i)
  have e := congrArg (pairing (wt m) g) h
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simpa [t, this] using e

/-- A finite nonempty sum of translates invariant at level K. -/
private theorem trace_witness (hf : Global k f) (K : ℕ) :
    ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
      InvAt k (Gamma1 K) (∑ i, f ∣[k] γ i) := by
  obtain ⟨N, hN, hf'⟩ := hf.inv
  let S := (Gamma1 K).map (red N)
  let := Fintype.ofFinite S
  choose γ hγ eγ using (fun i : S =>
    show ∃ γ ∈ Gamma1 K, red N γ = i from i.property)
  let e := (Fintype.equivFin S).symm
  refine ⟨_, Fintype.card_pos, fun i => γ (e i), fun i => hγ _, ?_⟩
  rw [Equiv.sum_comp e (fun i => f ∣[k] γ i)]
  intro δ hδ
  let d : S := ⟨red N δ, δ, hδ, rfl⟩
  rw [SlashAction.sum_slash]
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ (fun i => ?_)
  rw [← SlashAction.slash_mul]
  apply hf'.congr_red
  rw [map_mul, eγ, eγ]
  rfl

theorem trace_iff [NeZero K] (hf : Global (wt m) f) :
    TraceZero m K f ↔ ∀ g : Forms m K, pairing (wt m) f g = 0 := by
  refine ⟨fun h g => h.orthogonal hf (of_gamma1 g) (invAt g), ?_⟩
  intro h
  obtain ⟨r, hr, γ, hγ, inv⟩ := trace_witness hf K
  let g := ∑ i, f ∣[wt m] γ i
  have hg : Global (wt m) g := Global.sum fun i _ => hf.slash_SL _
  refine ⟨r, hr, γ, hγ, pairing_definite hg ?_⟩
  change pairing (wt m) g (∑ i, f ∣[wt m] γ i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e := pairing_slash_SL hg hf (γ i)
  rw [inv _ (hγ i)] at e
  exact e.trans (pairing_symm_zero (h (hg.bundle inv)))

theorem pairing_W_zero (hf : Global k f) (hg : Global k g) (h : 0 < N) :
    pairing k (f ∣[k] W N) g = 0 ↔ pairing k f (g ∣[k] W N) = 0 := by
  have e := pairing_slash hf (hg.slash (W N)) (pos_W h)
  rw [slash_W_twice h, map_smul, smul_eq_mul, det_W h, Rat.cast_natCast] at e
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← mul_eq_zero_iff_left (zpow_ne_zero (k-2) (neg_ne_zero.mpr hn)), e,
    mul_eq_zero_iff_left (zpow_ne_zero _ hn)]

/-- Local newness conditions. -/
def NewAt (m N p : ℕ) (f : ℍ → ℂ) : Prop :=
  TraceZero m (N/p) f ∧ TraceZero m (N/p) (fricke m N f)

variable {p d : ℕ}

theorem newAt_iff (hf : Global (wt m) f) (h : 0 < N) (hd : p ∣ N) :
    NewAt m N p f ↔
      (∀ g : Forms m (N/p), pairing (wt m) f g = 0) ∧
      (∀ g : Forms m (N/p), pairing (wt m) f (degenerate m p g) = 0) := by
  have hp := Nat.pos_of_dvd_of_pos hd h
  have hK := Nat.div_pos (Nat.le_of_dvd h hd) hp
  have : NeZero (N/p) := ⟨hK.ne'⟩
  rw [NewAt, fricke_eq, trace_iff hf, trace_iff (hf.slash _), and_congr_right_iff]
  have aux (g : Forms m (N/p)) :
      pairing (wt m) (f ∣[wt m] W N) g = 0 ↔
      pairing (wt m) f (degenerate m p (frickeSlash (N/p) (wt m) g)) = 0 := by
    rw [pairing_W_zero hf (of_gamma1 g) h, degenerate, coe_frickeSlash,
      ← SlashAction.slash_mul, W_mulV hK hp, Nat.div_mul_cancel hd]
  simp_rw [aux]
  intro _
  constructor
  · intro hh g
    obtain ⟨x, rfl⟩ := frickeSlash_surjective _ _ g
    exact hh x
  · exact fun hh g => hh _

theorem V_mul (hK : 0 < K) (hd : 0 < d) :
    Vmat K * Vmat d = Vmat (K*d) := by
  apply Units.ext
  rw [Units.val_mul, val_V hK, val_V hd, val_V (Nat.mul_pos hK hd), Matrix.mul_fin_two]
  simp

theorem V_one : Vmat 1 = 1 := by
  apply Units.ext
  rw [val_V one_pos, Units.val_one, Matrix.one_fin_two, Nat.cast_one]

theorem degenerate_one (m : ℕ) (f : ℍ → ℂ) : degenerate m 1 f = f := by
  rw [degenerate, V_one, SlashAction.slash_one]

theorem degenerate_level (h : 0 < N) (hd : K*d ∣ N) (g : Forms m K) :
    ∃ g' : Forms m N, ⇑g' = degenerate m d g := by
  have hK := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos hd h)
  have hd' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd h)
  have : NeZero K := ⟨hK.ne'⟩
  exact ⟨((of_gamma1 g).slash (Vmat d)).bundle
    (((invAt g).slash_V hK hd').mono (gamma1_le hd)), rfl⟩

theorem isNew_iff (hf : Global (wt m) f) (h : 0 < N) :
    IsNew m N f ↔
      ∀ (K d : ℕ), K < N → K*d ∣ N → ∀ g : Forms m K,
        pairing (wt m) f (degenerate m d g) = 0 := by
  constructor
  · intro hn K d hK hd g
    by_cases e : d = 1
    · subst d
      rw [mul_one] at hd
      rw [degenerate_one]
      obtain ⟨r, rfl⟩ := hd
      have hne : r ≠ 1 := by rintro rfl; simp at hK
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      have hp' : p ∣ K*r := hd.trans (dvd_mul_left ..)
      have hr : K ∣ K*r/p := by rw [Nat.mul_div_assoc K hd]; exact dvd_mul_right ..
      exact ((newAt_iff hf h hp').mp (hn p hp hp')).1 (raise hr g)
    · obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd e
      have hd' : p ∣ K*d := hp'.trans (dvd_mul_left ..)
      have hpN := hd'.trans hd
      obtain ⟨g', eg⟩ := degenerate_level
        (Nat.div_pos (Nat.le_of_dvd h hpN) hp.pos)
        (show K*(d/p) ∣ N/p from by
          rw [← Nat.mul_div_assoc K hp']
          exact Nat.div_dvd_div hd' hd) g
      have hd0 := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd h)
      have hq := Nat.div_pos (Nat.le_of_dvd hd0 hp') hp.pos
      have e' := ((newAt_iff hf h hpN).mp (hn p hp hpN)).2 g'
      rw [eg, degenerate, degenerate, ← SlashAction.slash_mul, V_mul hq hp.pos,
        Nat.div_mul_cancel hp'] at e'
      exact e'
  · intro hn p hp hd
    have hk := Nat.div_lt_self h hp.one_lt
    refine (newAt_iff hf h hd).mpr ⟨?_, hn _ p hk (dvd_of_eq (Nat.div_mul_cancel hd))⟩
    intro g
    simpa only [degenerate_one] using hn _ 1 hk (by rw [mul_one]; exact Nat.div_dvd_of_dvd hd) g

theorem petersson_new [NeZero N] [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma1 N)
    (F : SiegelDomain Γ) (f : Forms m N) :
    IsNew m N f ↔ PeterssonNew m N F f := by
  rw [isNew_iff (of_gamma1 f) (NeZero.pos N)]
  refine forall_congr' (fun K => forall_congr' (fun d =>
    forall_congr' (fun _ => forall_congr' (fun hd => forall_congr' (fun g => ?_)))))
  obtain ⟨g', eg⟩ := degenerate_level (NeZero.pos N) hd g
  have hv : (volume.real F.carrier : ℂ) ≠ 0 := by exact_mod_cast F.pos.ne'
  rw [← eg, pairing_integral (of_gamma1 f) (of_gamma1 g')
    ((invAt f).mono hΓ) ((invAt g').mono hΓ) F, div_eq_zero_iff]
  simp only [hv, or_false]

theorem domain (N : ℕ) [NeZero N] :
    ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ Γ ≤ Gamma1 N ∧ Nonempty (SiegelDomain Γ) := by
  obtain ⟨Γ, hΓ, hfin, h⟩ := exists_refinement (Gamma1 N)
  exact ⟨Γ, hfin, hΓ, h⟩

/-! ### Unramified matrix coefficients -/

theorem pairing_adjoint (hf : Global k f) (hg : Global k g) (hp : 0 < p) :
    pairing k f (g ∣[k] adj p) = pairing k (f ∣[k] Vmat p) g := by
  have e := pairing_slash hf (hg.slash (adj p)) (pos_V hp)
  rw [← SlashAction.slash_mul, adj_mul_V hp, slash_Z (by positivity), map_smul,
    smul_eq_mul, det_V hp, Rat.cast_natCast] at e
  exact mul_left_cancel₀ (zpow_ne_zero _ (by exact_mod_cast hp.ne')) e.symm

namespace Newform

variable (f : Newform m)

theorem global : Global (wt m) f := of_gamma1 f.form

theorem pairing_adj (hp : 0 < p) (h : p.Coprime f.level) :
    pairing (wt m) f (f.eps p • ((f : ℍ → ℂ) ∣[wt m] Vmat p)) =
      pairing (wt m) f ((f : ℍ → ℂ) ∣[wt m] adj p) := by
  obtain ⟨γ, hγ, e⟩ := adj_slash f.diamond hp h
  have h' := pairing_slash_SL f.global (f.global.slash (adj p)) γ
  rwa [e, invAt f.form γ hγ] at h'

theorem pairing_prime (hp : p.Prime) (h : p.Coprime f.level) :
    f.a p * pairing (wt m) f f =
      (p + 1 : ℂ) * pairing (wt m) f ((f : ℍ → ℂ) ∣[wt m] adj p) := by
  have t (b : ℕ) :
      pairing (wt m) f (((f : ℍ → ℂ) ∣[wt m] adj p) ∣[wt m] Umat b) =
        pairing (wt m) f ((f : ℍ → ℂ) ∣[wt m] adj p) := by
    have e := pairing_slash_U f.global (f.global.slash (adj p)) (b : ℤ)
    rwa [(invAt f.form).slash_U_int, Int.cast_natCast] at e
  rw [← smul_eq_mul, ← map_smul, ← op_eq f hp.pos, op_prime _ _ hp,
    map_add, map_sum, f.pairing_adj hp.pos h]
  simp_rw [t]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_mul, one_mul]

theorem conjugate_prime (hp : p.Prime) (h : ¬ p ∣ f.level) :
    conj (f.a p) = (f.eps p)⁻¹ * f.a p := by
  rw [eq_inv_mul_iff_mul_eq₀ (f.eps_ne_zero hp h)]
  apply mul_right_cancel₀ (pairing_pos f.global f.ne_zero).ne'
  have hc := hp.coprime_iff_not_dvd.mpr h
  have e := congrArg (starRingEnd ℂ) (f.pairing_prime hp hc)
  rw [pairing_adjoint f.global f.global hp.pos, map_mul, map_mul, map_add,
    map_natCast, map_one, conj_pairing, conj_pairing] at e
  rw [mul_assoc, e, f.pairing_prime hp hc, ← f.pairing_adj hp.pos hc, map_smul,
    smul_eq_mul, mul_left_comm]

theorem prime_ne (f : Newform 0) (hp : p.Prime) (h : p.Coprime f.level) :
    f.a p ≠ (p + 1 : ℂ) := by
  intro h'
  let g := (f : ℍ → ℂ) ∣[wt 0] Vmat p
  have e₁ : pairing (wt 0) g f = pairing (wt 0) f f := by
    have e := f.pairing_prime hp h
    rw [h', pairing_adjoint f.global f.global hp.pos] at e
    exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero p) e.symm
  have e₂ : pairing (wt 0) f g = pairing (wt 0) f f := by
    rw [← conj_pairing, e₁, conj_pairing]
  have e₃ : pairing (wt 0) g g = pairing (wt 0) f f := by
    simpa [wt, g] using pairing_slash f.global f.global (pos_V hp.pos)
  have e : g = (f : ℍ → ℂ) := by
    refine sub_eq_zero.mp <| pairing_definite ((f.global.slash _).sub f.global) ?_
    change pairing (wt 0) (g - f) (g - f) = 0
    simp [e₁, e₂, e₃]
  have t := (hasQ f.form).slash_Vmat (wt 0) hp.pos
  dsimp only [g] at e
  rw [e] at t
  have e₁' := (hasQ f.form).unique t one_pos 1
  rw [f.normalized, ite_eq_right hp.not_dvd_one, mul_zero] at e₁'
  exact one_ne_zero e₁'

end Newform
end Weight

/-! ### Changing the ambient level in the local trace tests -/

section CRT
variable {M N : ℕ}

private theorem two_congruences {x y : ℤ} (h : (x : ZMod (M.gcd N)) = y) :
    ∃ z : ℤ, (z : ZMod M) = x ∧ (z : ZMod N) = y := by
  obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  rw [Nat.gcd_eq_gcd_ab] at hr
  refine ⟨x + M * (M.gcdA N * r), by simp, ?_⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨M.gcdB N * r, ?_⟩
  linear_combination hr

private theorem lcm_congruence {x y : ℤ} (h : (x : ZMod M) = y) (h' : (x : ZMod N) = y) :
    (x : ZMod (M.lcm N)) = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← Int.dvd_natAbs, Int.natCast_dvd_natCast] at *
  exact Nat.lcm_dvd h h'

open Matrix

/-- Compatible reductions of two SL matrices modulo M and N can
simultaneously be lifted. -/
theorem two_red {γ δ : SL(2, ℤ)} (h : red (M.gcd N) γ = red (M.gcd N) δ) :
    ∃ σ : SL(2, ℤ), red M σ = red M γ ∧ red N σ = red N δ := by
  choose a ha ha' using (fun i j => two_congruences (M := M) (N := N) (x := γ i j) (y := δ i j)
    (congrArg (fun s : SL(2, ZMod (M.gcd N)) => s i j) h))
  let A := Matrix.of a
  have det (m) (x : SL(2, ℤ)) (hx : ∀ i j, (a i j : ZMod m) = x i j) :
      (A.det : ZMod m) = ((1 : ℤ) : ZMod m) := by
    have e : A.map Int.cast = (red m x).val := Matrix.ext hx
    rw [Int.cast_det, e, (red m x).property, Int.cast_one]
  have e := lcm_congruence (det M γ ha) (det N δ ha')
  rw [Int.cast_det, Int.cast_one] at e
  obtain ⟨σ, hσ⟩ := Elliptic.SL2_surjective_mod (M.lcm N) ⟨_, e⟩
  have H {m} (hd : m ∣ M.lcm N) (i j) : (σ i j : ZMod m) = a i j := by
    have e' : (σ i j : ZMod (M.lcm N)) = a i j :=
      congrArg (fun s : SL(2, ZMod (M.lcm N)) => s i j) hσ
    simpa using congrArg (ZMod.castHom hd (ZMod m)) e'
  refine ⟨σ, ?_, ?_⟩
  · ext i j
    exact (H (Nat.dvd_lcm_left ..) i j).trans (ha i j)
  · ext i j
    exact (H (Nat.dvd_lcm_right ..) i j).trans (ha' i j)

theorem translate_gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ModularGroup.T ^ (-γ 0 1) * γ ∈ Γ(N) := by
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem ..).mp hγ
  rw [Gamma_mem]
  simp [ModularGroup.coe_T_zpow, mul_apply, Fin.sum_univ_two, ha, hd, hc]

theorem InvAt.lift_slash (hf : InvAt k (Gamma1 N) f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 (N.gcd M)) :
    ∃ σ ∈ Γ(M), f ∣[k] σ = f ∣[k] γ := by
  let t := ModularGroup.T ^ (-γ 0 1)
  obtain ⟨σ, hσ, hσ'⟩ := two_red (M := N) (N := M) (γ := t*γ) (δ := 1)
    (by rw [map_one]; exact translate_gamma hγ)
  refine ⟨σ, show red M σ = 1 by rw [hσ', map_one], ?_⟩
  rw [(hf.mono (gamma_le_gamma1 _)).congr_red hσ, SlashAction.slash_mul,
    hf t (T_zpow_mem ..)]

end CRT

open Matrix

variable {m N M p d : ℕ}

/-- Integral conjugate under V-dilation. -/
theorem transport_V (h : 0 < d) (γ : SL(2, ℤ))
    (hb : (d : ℤ) ∣ γ 0 1) (hc : (M : ℤ) ∣ d * γ 1 0)
    (hd : (γ 1 1 : ZMod M) = 1) :
    ∃ δ ∈ Gamma1 M, Vmat d * qsl δ = qsl γ * Vmat d := by
  obtain ⟨b, e⟩ := hb
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, b; d * γ 1 0, γ 1 1], by
    have h := γ.property
    rw [det_fin_two, e, mul_comm (d : ℤ), mul_assoc b] at h
    simpa using h⟩
  have hδ : δ ∈ Gamma0 M := Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc)
  refine ⟨δ, gamma1_of_gamma0 hδ hd, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, val_V h, val_qsl, val_qsl,
    mul_fin_two, mul_fin_two, e]
  simp [δ, mul_comm]

namespace Weight

/-- If a trace vanishes at the gcd level, it vanishes also at the
other level, even after d-dilation for d dividing that level. -/
theorem TraceZero.lift (hf : InvAt (wt m) (Gamma1 N) f)
    (ht : TraceZero m (N.gcd M) f) (h : 0 < d) (hd : d ∣ M) :
    TraceZero m M (f ∣[wt m] Vmat d) := by
  obtain ⟨r, hr, γ, hγ, e⟩ := ht
  have aux (i) : ∃ δ ∈ Gamma1 M,
      (f ∣[wt m] Vmat d) ∣[wt m] δ = (f ∣[wt m] γ i) ∣[wt m] Vmat d := by
    obtain ⟨σ, hσ, eσ⟩ := hf.lift_slash (hγ i)
    obtain ⟨-, hb, hc, hd'⟩ := Gamma_mem.mp hσ
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb hc
    obtain ⟨δ, hδ, eδ⟩ := transport_V h σ ((Int.ofNat_dvd.mpr hd).trans hb)
      (dvd_mul_of_dvd_right hc _) hd'
    refine ⟨δ, hδ, ?_⟩
    rw [← slash_qsl, ← SlashAction.slash_mul, eδ, SlashAction.slash_mul, slash_qsl, eσ]
  choose δ hδ eδ using aux
  refine ⟨r, hr, δ, hδ, ?_⟩
  simp_rw [eδ]
  rw [← SlashAction.sum_slash, e, SlashAction.zero_slash]

/-- Local newness persists under raising level away from p. -/
theorem NewAt.raise (hn : NewAt m N p f) (hf : InvAt (wt m) (Gamma1 N) f)
    (h : 0 < N) (hp : p ∣ N) (hd : 0 < d) (hc : p.Coprime d) :
    NewAt m (N*d) p f := by
  let M := N*d/p
  have eM : M = N/p*d := by
    dsimp [M]
    rw [mul_comm N, Nat.mul_div_assoc d hp, mul_comm]
  have e : N.gcd M = N/p := by
    calc
      _ = (N/p*p).gcd (N/p*d) := by rw [Nat.div_mul_cancel hp, eM]
      _ = _ := by rw [Nat.gcd_mul_left, hc, mul_one]
  obtain ⟨h₁, h₂⟩ := hn
  rw [← e] at h₁ h₂
  constructor
  · have t := TraceZero.lift hf h₁ one_pos (one_dvd _)
    rwa [V_one, SlashAction.slash_one] at t
  · rw [fricke_eq, ← W_mulV h hd, SlashAction.slash_mul]
    exact TraceZero.lift (hf.slash_W h) h₂ hd (by change d ∣ M; rw [eM]; exact dvd_mul_left ..)

end Weight
end OAI.NumberTheory.Transcendence.MixedTate.Modular
