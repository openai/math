module

public import OAI.NumberTheory.Transcendence.MixedTate.Kalman
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
import Mathlib.RingTheory.Filtration

/-!
# From rigidity to exact relation stability

For an integral vector with zero evaluation, rigidity forces every small
lift of every multiple of a Galois translate (modulo the primary level) to
have zero evaluation too. Pigeonholing, then p-adic separation in a finite
module, implies exact vanishing on the Galois translate.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman

open Matrix Filter Arith

variable {ι : Type} [Fintype ι]

/-- Simultaneous short lift of a multiple, with a bound on the multiplier. -/
lemma short {q d : ℕ} [NeZero q] (hd : 0 < d) (a : ι → ZMod q) :
    ∃ m : ℕ, 0 < m ∧ m ≤ d ^ Fintype.card ι ∧
      ∃ v : ι → ℤ, (∀ i, ‖v i‖ * d ≤ (q:ℝ)) ∧ (fun i => (v i : ZMod q)) = m • a := by
  classical
  let color (z : ZMod q) : Fin d :=
    ⟨(d * z.val) / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      (Nat.mul_lt_mul_of_pos_left z.val_lt hd)⟩
  have close {x y} (h : color x = color y) :
      ‖(x.val : ℤ) - y.val‖ * d ≤ (q:ℝ) := by
    have hdiv : (d * x.val) / q = (d * y.val) / q := congrArg Fin.val h
    rw [Int.norm_eq_abs, mul_comm, ← abs_of_nonneg (a := (d:ℝ)) (by positivity),
      ← abs_mul]
    have h₁ := Nat.mod_add_div (d * x.val) q
    rw [hdiv] at h₁
    have h₂ := Nat.mod_add_div (d * y.val) q
    have hx := Nat.mod_lt (d * x.val) (NeZero.pos q)
    have hy := Nat.mod_lt (d * y.val) (NeZero.pos q)
    have : |(d:ℤ) * ((x.val : ℤ) - y.val)| ≤ q := by
      rw [mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, abs_le]
      omega
    exact_mod_cast this
  let f (t : Fin (d ^ Fintype.card ι + 1)) (i : ι) := color (t.val • a i)
  obtain ⟨x, y, lt, eq⟩ : ∃ x y, x < y ∧ f x = f y := by
    obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact (lt_or_gt_of_ne ne).elim (fun h => ⟨x, y, h, eq⟩) (fun h => ⟨y, x, h, eq.symm⟩)
  refine ⟨y.val - x.val, by omega, by omega,
    fun i => (y.val • a i).val - ((x.val • a i).val:ℤ),
    fun i => close (congrFun eq.symm i), ?_⟩
  rw [sub_nsmul _ (show x.val ≤ y.val from lt.le)]
  ext
  simp [sub_eq_add_neg]

/-- Krull separation applied to multiples of an input.

We work in the image of an evaluation map on the p-adic lattice.
If a small multiple m of a value is divisible there by p^N, lose
at most log base p of m digits by cancelling m. The resulting
divisibility of the original value suffices for separation. -/
lemma vanishes {p : ℕ} [Fact p.Prime] [Module ℤ_[p] ℂ]
    (a : ι → ℤ_[p]) (t : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℂ)
    (h : ∀ k : ℕ, ∃ N ≥ k, ∃ m : ℕ, 0 < m ∧ m < p^(N-k) ∧ ∃ v,
      t v = 0 ∧ ∀ i, PadicInt.toZModPow N (v i) = m • PadicInt.toZModPow N (a i)) :
    t a = 0 := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hp : (p : ℤ_[p]) ∈ I := by
    rw [show I = _ from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  suffices hmem : t.rangeRestrict a ∈ ⨅ k : ℕ, I ^ k • (⊤ : Submodule ℤ_[p] t.range) by
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I (Ideal.IsPrime.ne_top inferInstance),
      Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  rw [Submodule.mem_iInf]
  intro k
  obtain ⟨N, hN, m, hm, hm', v, hv, eq⟩ := h k
  have hmdiv : (m : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (N-k) := by
    apply (ValuationRing.dvd_total _ _).resolve_right
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_natCast, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd hm d).not_gt hm'
  obtain ⟨r, hr⟩ := hmdiv
  have hdiv (i) : (p : ℤ_[p]) ^ N ∣ (m • a - v) i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul, eq, sub_self]
  choose b hb using hdiv
  have hb' : t (m • a - v) = t (((p : ℤ_[p]) ^ N) • b) := congrArg t (funext hb)
  rw [map_sub, map_nsmul, hv, sub_zero, map_smul] at hb'
  have he : t.rangeRestrict a = ((p : ℤ_[p]) ^ k) • (r • t.rangeRestrict b) := by
    apply Subtype.ext
    change t a = _ • (_ • t b)
    apply (nsmul_right_inj hm.ne').mp
    rw [hb', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, smul_smul, mul_right_comm,
      ← hr, ← pow_add, Nat.sub_add_cancel hN]
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) Submodule.mem_top

variable [DecidableEq ι] (p : Nat.Primes) {K : IntermediateField ℚ ℂ} (P : GL ι ℂ)
    (gal : GK K →* GL ι ZHat)

local notation "post" s => MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal

variable (rigid : ∀ᶠ s : ℕ in atTop, ∀ᶠ B : ℝ in atTop,
      Rigid s p K P ((GeneralLinearGroup.map (ZHat.mod (level s p))).comp gal) B)
    (f : ι → qbar) (hf : ∀ i, (f i : ℂ) ∈ K) (e : ι → ℤ)

local notation:max "probe" x:max => ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ x))

include rigid hf in
lemma kills_short (he : probe (fun i => (e i : ℂ)) = 0) :
    ∀ᶠ s in atTop, ∀ v : ι → ℤ,
      (∀ i, ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p) →
      (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K (post s) e →
      probe (fun i => (v i : ℂ)) = 0 := by
  have small : ∀ᶠ s in atTop, ∀ i, ‖e i‖ ≤ 2 ^ s := by
    exact eventually_all.mpr fun i =>
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2) |>.eventually
        (eventually_ge_atTop _)
  filter_upwards [rigid, small, eventually_ge_atTop p.val,
    eventually_ge_atTop (Fintype.card ι ^ 2), eventually_ge_atTop (Module.finrank ℚ K)]
    with s hr se sp si sk
  intro v hv reach
  by_contra nz
  -- Increase the height budget until v counts as a transverse lift.
  let z := probe (fun i => (v i : ℂ))
  obtain ⟨B, rigidB, b1, b2, b3⟩ := (hr.and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (affineHeight f)).and (eventually_ge_atTop (-Real.log ‖z‖))))).exists
  refine rigidB f e v ?_ reach
  refine ⟨si, sp, sk.trans (Nat.lt_two_pow_self.le), b1, hf, b2, se, ?_, hv, ?_⟩
  · rw [he, norm_zero]
    positivity
  · exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr nz)).mp (neg_le.mp b3)

lemma room (k b : ℕ) :
    ∀ᶠ s in atTop, k ≤ digits s ∧
      (alphabet s ^ 100) ^ b < p.val ^ (digits s - k) := by
  filter_upwards [eventually_ge_atTop (k + 100*b + 2)] with s hs
  suffices h : k + s ^ 10000 * (100 * b) < digits s by
    refine ⟨(Nat.le_add_right ..).trans h.le, ?_⟩
    rw [alphabet_def, ← pow_mul, ← pow_mul]
    exact lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_sub_iff_add_lt'.mpr h))
      (Nat.pow_le_pow_left p.2.two_le _)
  rw [digits_def]
  have h : 10000 + 1 ≤ (20000 : ℕ) := by decide
  generalize 10000 = a at h ⊢
  generalize 20000 = d at h ⊢
  have sp : 0 < s := by omega
  have sap : 0 < s ^ a := pow_pos sp _
  calc
    _ ≤ s ^ a * (k + 100*b) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ sap) _
    _ < s ^ a * s := Nat.mul_lt_mul_of_pos_left (by omega) sap
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right sp h

lemma reduced_mem (s : ℕ) (σ : GK K) :
    (fun i => ZHat.mod (primary s p)
      (((gal σ).val *ᵥ (fun i => (e i : ZHat))) i)) ∈ reachable s p K (post s) e := by
  apply Submodule.subset_span
  refine ⟨σ, ?_⟩
  have hh :
      (((post s) σ).val.map (project s p)) =
      (gal σ).val.map (ZHat.mod (primary s p)) := by
    ext i j
    exact ZHat.cast_mod (primary_dvd_level s p) _
  funext i
  beta_reduce
  rw [hh]
  rw [RingHom.map_mulVec]
  simp [Function.comp_def]

include rigid hf in
/-- Stability of the zero along a Galois orbit, if the system passes the
rigidity tests at sufficiently large scales. -/
public theorem rigid_exact
    (he : (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ))) = 0)
    (φ : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    (fun i => (f i : ℂ)) ⬝ᵥ
      ((P * GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ))) = 0 := by
  let y := (gal σ).val *ᵥ (fun i => (e i : ZHat))
  let a (i) := y i p
  let := φ.toAlgebra
  let t : (ι → ℤ_[p.val]) →ₗ[ℤ_[p.val]] ℂ :=
    { toFun := fun x => probe (fun i => φ (x i))
      map_add' := by
        intro x y
        rw [show (fun i => φ ((x+y) i)) = (fun i => φ (x i)) + (fun i => φ (y i)) from
          funext fun _ => map_add _ _ _, mulVec_add, dotProduct_add]
      map_smul' := by
        intro c x
        rw [show (fun i => φ ((c • x) i)) = c • (fun i => φ (x i)) from
          funext fun _ => map_mul _ _ _, mulVec_smul, dotProduct_smul]
        rfl }
  have ha :
      (GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ)) = fun i => φ (a i) := by
    funext i
    change _ = φ.comp (ZHat.proj p) (((gal σ).val *ᵥ _) i)
    rw [RingHom.map_mulVec]
    simp [Function.comp_def]
  rw [Units.val_mul, ← mulVec_mulVec, ha]
  change t a = 0
  apply vanishes
  intro k
  obtain ⟨s, kill, hN, big⟩ :=
    ((kills_short p P gal rigid f hf e he).and (room p k (Fintype.card ι))).exists
  obtain ⟨m, hm, hm', v, hv, eq⟩ :=
    short (pow_pos (NeZero.pos (alphabet s)) 100) (fun i => ZHat.mod (primary s p) (y i))
  refine ⟨digits s, hN, m, hm, hm'.trans_lt big, fun i => (v i : ℤ_[p.val]), ?_, ?_⟩
  · change probe (fun i => φ (v i : ℤ_[p.val])) = 0
    simp only [map_intCast]
    apply kill
    · intro i
      have h := hv i
      rw [Nat.cast_pow] at h
      exact h.trans (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)))
    · rw [eq]
      exact Submodule.smul_of_tower_mem _ _ (reduced_mem p gal e s σ)
  · intro i
    rw [map_intCast]
    change _ = m • PadicInt.toZModPow (digits s) (y i p)
    rw [← ZHat.mod_prime_pow]
    exact congrFun eq i

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
