module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTaylor
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveLevel
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveArithmeticSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.BoundedDen

/-!
# The torsion modular forms of weights two and three

* Define T[k,v] for nonzero rows v mod N, k=2 or 3: evaluate
  the normalized coordinates X or Y at the corresponding torsion point.
  These transform under slash action as v does under right multiplication,
  and separate elements of SL₂ mod N. Consequently generate along with
  the level-one weak forms.
* We prove a coefficient theorem for T[k,v] with dependence on v₁ made
  explicit via the standard additive character, using the padded Lambert
  expansions.
* As consequences we have the padding theorem for Γ₁(N), and weak
  arithmetic (bounded denominators).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix Manifold

variable {N k : ℕ}

/-- A row mod N. -/
abbrev Row (N : ℕ) := Fin 2 → ZMod N

variable {v w : Row N}

def arg (v : Row N) (z : ℍ) : ℂ := ((v 0).val * (z : ℂ) + (v 1).val) / N

/-- Coordinate modular form. -/
def torsion (k : ℕ) (v : Row N) (z : ℍ) : ℂ :=
  coord k (weierX z (arg v z)) (weierY z (arg v z))

lemma row_ext (h : v 0 = w 0) (h' : v 1 = w 1) : v = w := by
  funext i; fin_cases i <;> assumption

lemma deck_ne (hv : v ≠ 0) (α : Deck N) : v ᵥ* α.val ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.vecMul_one v]
  have e : α.val * α⁻¹.val = 1 :=
    congrArg (fun α : Deck N => α.val) (mul_inv_cancel α)
  rw [← e, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

variable [NeZero N]

private lemma in_lat (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N ∈ lat z ↔ (a : ZMod N) = 0 ∧ (b : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using tors_mem z a b N (by exact_mod_cast NeZero.ne N)

lemma arg_not_mem (hv : v ≠ 0) (z : ℍ) : arg v z ∉ lat z := by
  have h := in_lat (N := N) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, h]
  exact fun ⟨a,b⟩ => hv (row_ext a b)

lemma diff_arg (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N - arg w z ∈ lat z ↔ (a : ZMod N) = w 0 ∧ (b : ZMod N) = w 1 := by
  have h := in_lat (N := N) z (a - (w 0).val) (b - (w 1).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero, sub_eq_zero] at h
  rw [arg, ← h, ← sub_div, add_sub_add_comm, ← sub_mul]

lemma arg_sub (z : ℍ) : arg v z - arg w z ∈ lat z ↔ v = w := by
  have h := diff_arg (w := w) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.trans ⟨fun ⟨a,b⟩ => row_ext a b, fun e => by simp [e]⟩

lemma arg_add (z : ℍ) : arg v z + arg w z ∈ lat z ↔ v + w = 0 := by
  have h := in_lat (N := N) z ((v 0).val + (w 0).val) ((v 1).val + (w 1).val)
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, arg, ← add_div, add_add_add_comm, ← add_mul, h]
  exact ⟨fun ⟨a,b⟩ => row_ext a b, fun e => ⟨congrFun e 0, congrFun e 1⟩⟩

lemma torsionX_eq (hv : v ≠ 0) (hw : w ≠ 0) (z : ℍ) :
    torsion 2 v z = torsion 2 w z ↔ v = w ∨ v + w = 0 := by
  change _ / tatePeriod ^ 2 = _ / tatePeriod ^ 2 ↔ _
  rw [div_left_inj' (pow_ne_zero _ tatePeriod_ne_zero),
    X_eq_iff (arg_not_mem hv z) (arg_not_mem hw z), arg_sub, arg_add]

lemma torsionY_zero (z : ℍ) : torsion 3 v z = 0 ↔ v + v = 0 := by
  change _ / tatePeriod ^ 3 = 0 ↔ _
  rw [div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero), zero_mul, Y_zero, two_mul, arg_add]

lemma torsion_ext (hv : v ≠ 0) (hw : w ≠ 0) {z : ℍ}
    (hx : torsion 2 v z = torsion 2 w z) (hy : torsion 3 v z = torsion 3 w z) :
    v = w :=
  (arg_sub _).mp (cubic_inj (arg_not_mem hv z) (arg_not_mem hw z)
    ((div_left_inj' (pow_ne_zero 2 tatePeriod_ne_zero)).mp hx)
    ((div_left_inj' (pow_ne_zero 3 tatePeriod_ne_zero)).mp hy))

lemma denom_arg (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z * arg v (γ • z) - arg (v ᵥ* (red N γ).val) z ∈ lat z := by
  have h := denom_linv γ z (fun i => (v i).val)
  simp only [Int.cast_natCast] at h
  rw [arg, ← mul_div_assoc, h, diff_arg]
  suffices ∀ i, (((((fun j => ((v j).val : ℤ)) ᵥ* γ.val) i) : ℤ) : ZMod N) =
      (v ᵥ* (red N γ).val) i from ⟨this _, this _⟩
  intro i
  simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, red_apply]

lemma slash_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (γ : SL(2, ℤ)) :
    torsion k v ∣[(k : ℤ)] γ = torsion k (v ᵥ* (red N γ).val) := by
  funext z
  rw [SL_slash_apply, zpow_neg, zpow_natCast]
  rcases hk with rfl | rfl
  · simp only [torsion, coord, ite_true, weierX]
    rw [← X_eq (denom_arg (v := v) γ z), (std_scale γ z).X]
    ring
  · simp only [torsion, coord, show (3:ℕ) ≠ 2 by decide, ite_false, weierY]
    rw [← Y_eq (denom_arg (v := v) γ z), (std_scale γ z).Y]
    ring

lemma fixed_torsion (hk : k = 2 ∨ k = 3) (v : Row N) : InvAt k Γ(N) (torsion k v) := by
  intro γ hγ
  rw [slash_torsion hk, show red N γ = 1 from hγ, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one]

lemma act_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (α : Deck N) :
    act k α (torsion k v) = torsion k (v ᵥ* α.val) := by
  rw [act, slash_torsion hk, red_rep]

lemma holo_torsion [Weighted] (k : ℕ) (hv : v ≠ 0) : MDiff (torsion k v) := by
  intro z
  have ha : AnalyticAt ℂ (fun x => (ofComplex x : ℂ)) (z : ℂ) :=
    analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm
  have hu : AnalyticAt ℂ (arg v ∘ ofComplex) (z : ℂ) :=
    ((analyticAt_const.mul ha).add analyticAt_const).div_const
  have hpair := analyticAt_id.prod hu
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hn : arg v (ofComplex z) ∉ lat z := by
    rw [ofComplex_apply]
    exact arg_not_mem hv z
  unfold torsion coord
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact ((Weighted.analytic_X hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt
  · simp only [ite_eq_right hk]
    exact ((Weighted.analytic_Y hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt

/-! ## Lambert formulas -/

open ZMod (stdAddChar)

lemma char_primitive (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
  rw [← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp _ (NeZero.ne N)

lemma char_surj {A : ℂ} (hA : A ^ N = 1) : ∃ b : ZMod N, stdAddChar b = A := by
  obtain ⟨i, _, rfl⟩ := (char_primitive N).eq_pow_of_pow_eq_one hA
  exact ⟨_, AddChar.map_nsmul_eq_pow ..⟩

lemma char_pow (b : ZMod N) : stdAddChar b ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

lemma char_ne_one (hv : v ≠ 0) (hm : (v 0).val = 0) : stdAddChar (v 1) ≠ 1 := by
  intro e
  apply hv
  exact row_ext ((ZMod.val_eq_zero _).mp hm)
    (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))

lemma padFactor_ne (k : ℕ) (hv : v ≠ 0) :
    padFactor k (v 0).val (stdAddChar (v 1)) ≠ 0 := by
  unfold padFactor
  apply mul_ne_zero _ (by norm_num)
  split
  · rename_i hm; exact pow_ne_zero _ (sub_ne_zero.mpr (char_ne_one hv hm).symm)
  · exact one_ne_zero

lemma ex_arg (v : Row N) (z : ℍ) :
    ex (arg v z) = stdAddChar (v 1) * q N z ^ (v 0).val := by
  have h₁ : ex ((v 1).val / (N:ℂ)) = stdAddChar (v 1) := by
    have h := ZMod.stdAddChar_coe (N := N) (v 1).val
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
    rw [ex, h, ← mul_div_assoc]
    rfl
  have h₂ : ex ((z:ℂ) / N) = q N z := by simpa [q] using ex_q N z
  rw [arg, add_div, ex_add, h₁, mul_div_assoc, ex_nat, h₂, mul_comm]

def LambertFormula (N : ℕ) [NeZero N] (L : LambertData) : Prop :=
  ∀ v : Row N, v ≠ 0 → ∀ z : ℍ,
    let m := (v 0).val
    let A := stdAddChar (v 1)
    let t := q N z
    let u := A * t^m
    let u' := A^(N-1) * t^(N-m)
    LambertDomain (t^N) u ∧ ∀ k,
      torsion k v z = coord k (L.X (t^N) u u') (L.Y (t^N) u u')

lemma lambert_formula (N : ℕ) [NeZero N] [Weighted] : ∃ L, LambertFormula N L := by
  obtain ⟨L, h⟩ := Weighted.lambert
  refine ⟨L, ?_⟩
  intro v hv z m A t u u'
  have hA : ‖A‖ = 1 := by simp [A, ZMod.stdAddChar_apply]
  have ht : ‖t‖ < 1 := (q_mem _ z).2
  have he : ex z = t^N := by
    rw [q_pow]
    simpa [q] using ex_q (↑(1:ℕ)) z
  have ht' : ‖t^N‖ < 1 := he ▸ ex_lt z
  have hm : m < N := ZMod.val_lt _
  have hu : LambertDomain (t^N) u := by
    unfold u
    by_cases hm₀ : m = 0
    · rw [hm₀, pow_zero, mul_one]
      exact lambertDomain_unit ht' hA.le (char_ne_one hv hm₀)
    · apply lambertDomain_ball ht'
      rw [norm_mul, hA, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht hm₀
  have hu' : LambertDomain (t^N) u' := by
    apply lambertDomain_ball ht'
    unfold u'
    rw [norm_mul, norm_pow, hA, one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
  have e : u * u' = t^N := by
    unfold u u'
    rw [mul_mul_mul_comm, ← pow_add, ← pow_succ', show N-1+1=N by omega,
      show m + (N-m)=N by omega, char_pow, one_mul]
  refine ⟨hu, fun k => ?_⟩
  obtain ⟨-, hx, hy⟩ := h z _ _ _ _ he (ex_arg v z) e hu hu'
  rw [torsion, hx, hy]

open Filter Topology

lemma LambertFormula.pad {L : LambertData} (h : LambertFormula N L)
    (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) (z : ℍ) :
    padDisk L N k (v 0).val (stdAddChar (v 1)) (q N z) =
      padFactor k (v 0).val (stdAddChar (v 1)) * torsion k v z := by
  obtain ⟨hu, e⟩ := h v hv z
  rw [padDisk_eq L hk _ _ hu, e]

lemma bounded_torsion [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Bounded k (torsion k v) := by
  obtain ⟨L, h⟩ := lambert_formula N
  intro γ
  rw [slash_torsion hk]
  have hn := deck_ne hv (red N γ)
  generalize v ᵥ* (red N γ).val = w at hn ⊢
  have ht := ((pad_integral L (ZMod.val_lt (w 0)) k).analytic (stdAddChar (w 1))).continuousAt
  have hu := (ht.tendsto.comp (tendsto_q_zero N)).const_mul
    (padFactor k (w 0).val (stdAddChar (w 1)))⁻¹
  exact (hu.congr (f₂ := torsion k w) (fun z => by
    rw [Function.comp_apply, h.pad hk hn, inv_mul_cancel_left₀ (padFactor_ne k hn)])).isBigO_one ℝ

lemma weak_torsion [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Weak N k (torsion k v) :=
  (bounded_torsion hk hv).weak (fixed_torsion hk v) (holo_torsion k hv)

variable [Weighted]

open Polynomial LaurentSeries

/-- Padded coefficient theorem including dependence on the second coordinate. -/
theorem torsion_coeff (hk : k = 2 ∨ k = 3) (a : ZMod N) (n : ℤ) :
    ∃ p : Polynomial ℤ,
      (a = 0 → aeval (1:ℂ) p = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
      ∀ v : Row N, v ≠ 0 → v 0 = a →
        aeval (stdAddChar (v 1)) p = padFactor k a.val (stdAddChar (v 1)) *
          (expansion N (torsion k v)).coeff n := by
  obtain ⟨L, h⟩ := lambert_formula N
  have hp :
      ∃ p : Polynomial ℤ,
        (a = 0 → aeval (1:ℂ) p = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
        ∀ A, aeval A p = (taylorSeries 0 (padDisk L N k a.val A) : ℂ⸨X⸩).coeff n := by
    rcases lt_or_ge n 0 with hn | hn
    · exact ⟨0, by simp [hn.ne], fun A => by rw [map_zero, (hasOrder_coe _).coeff_eq_zero hn]⟩
    lift n to ℕ using hn
    obtain ⟨p, hp⟩ := pad_poly L (ZMod.val_lt a) k n
    refine ⟨p, ?_, fun A => by rw [coeff_coe_powerSeries, hp]⟩
    rintro rfl
    simp [hp, pad_one]
  obtain ⟨p, hone, hp⟩ := hp
  refine ⟨p, hone, ?_⟩
  rintro v hv rfl
  have series := HasExpansion.ofDisk_taylor (N := N)
    ((pad_integral L (ZMod.val_lt (v 0)) k).analytic (stdAddChar (v 1)))
  have eq : padDisk L N k (v 0).val (stdAddChar (v 1)) ∘ q N =
      padFactor k (v 0).val (stdAddChar (v 1)) • torsion k v :=
    funext (h.pad hk hv)
  rw [eq] at series
  rw [hp, series.unique ((weak_torsion hk hv).has.smul _), HahnSeries.coeff_smul, smul_eq_mul]

/-- Generation at principal level by torsion and integral level-one weak forms. -/
theorem Closed.generate_torsion {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (base : ∀ k f, Weak 1 k f → Over ⊥ (expansion 1 f) → P k f)
    (tor : ∀ k : ℕ, k = 2 ∨ k = 3 → ∀ v : Row N, v ≠ 0 → P k (torsion k v))
    {k : ℤ} {f : ℍ → ℂ} (hf : Weak N k f) :
    P k f := by
  refine h.generate (h.base_int base) ?_ hf
  intro α hα
  obtain ⟨v, hne⟩ : ∃ v, v ≠ v ᵥ* α.val := by
    by_contra! hab
    apply hα
    apply Subtype.ext
    ext i j
    have e := hab (Pi.single i 1)
    rw [Matrix.single_vecMul, one_smul] at e
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun e.symm j
  have hv : v ≠ 0 := by rintro rfl; exact hne (Matrix.zero_vecMul _).symm
  have hw := deck_ne hv α
  by_cases hm : v + v ᵥ* α.val = 0
  · refine ⟨_, _, weak_torsion (.inr rfl) hv, tor _ (.inr rfl) _ hv, fun z => ?_⟩
    rw [act_torsion (.inr rfl)]
    exact fun hy => hne (torsion_ext hv hw ((torsionX_eq hv hw z).mpr (.inr hm)) hy)
  · refine ⟨_, _, weak_torsion (.inl rfl) hv, tor _ (.inl rfl) _ hv, fun z => ?_⟩
    rw [act_torsion (.inl rfl), Ne, torsionX_eq hv hw]; exact not_or.mpr ⟨hne, hm⟩

/-! ## Padding at Γ₁ level -/

omit [Weighted] in
lemma fixed_torsion_gamma1 (hk : k = 2 ∨ k = 3) (hv₀ : v 0 = 0) :
    InvAt k (Gamma1 N) (torsion k v) := by
  intro γ hγ
  obtain ⟨-, hd, hc⟩ := (Gamma1_mem ..).mp hγ
  have e : v ᵥ* (red N γ).val = v := by
    apply row_ext <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, hc, hd]
  rw [slash_torsion hk, e]

private lemma padForm_exists (N : ℕ) [NeZero N] (hk : k = 2 ∨ k = 3) (A : ℂ) :
    ∃ f : ModularForm (Gamma1 N) k, ∀ v : Row N, v ≠ 0 → v 0 = 0 → stdAddChar (v 1) = A →
      (f : ℍ → ℂ) = (12 : ℂ) • torsion k v := by
  by_cases h : ∃ v : Row N, v ≠ 0 ∧ v 0 = 0 ∧ stdAddChar (v 1) = A
  · obtain ⟨v, hv, hv₀, rfl⟩ := h
    refine ⟨(12 : ℂ) • bundle (fixed_torsion_gamma1 hk hv₀) (holo_torsion k hv)
      (bounded_torsion hk hv), ?_⟩
    intro w _ hw₀ e
    have : w = v := row_ext (hw₀.trans hv₀.symm) (ZMod.injective_stdAddChar e)
    subst w
    rfl
  · exact ⟨0, fun v h₁ h₂ h₃ => (h ⟨v, h₁, h₂, h₃⟩).elim⟩

theorem TorsionPad.assemblyStep : TorsionPad where
  forms N _ k hk := by
    choose f hf using padForm_exists N hk
    choose p hp using torsion_coeff hk (0 : ZMod N)
    refine ⟨f, fun n => p (N * n), ?_, ?_⟩
    · intro n
      have e := (hp (N * n)).1 rfl
      simp only [mul_eq_zero, Nat.cast_eq_zero, NeZero.ne, false_or] at e
      rw [← map_one (algebraMap ℤ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval,
        algebraMap_int_eq, Int.coe_castRingHom] at e
      dsimp only at e
      exact_mod_cast e
    · intro A hA hne
      obtain ⟨v, hv₀, hv, rfl⟩ : ∃ v : Row N, v 0 = 0 ∧ v ≠ 0 ∧ stdAddChar (v 1) = A := by
        obtain ⟨b, hb⟩ := char_surj hA
        refine ⟨![0,b], rfl, fun e => hne ?_, hb⟩
        rw [← hb, show b = 0 from congrFun e 1, AddChar.map_zero_eq_one]
      constructor
      · intro γ hγ
        rw [hf _ _ hv hv₀ rfl, SL_smul_slash, slash_torsion hk]
        symm
        apply hf _ _ (deck_ne hv _)
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, Gamma0_mem.mp hγ]
        · rw [← AddChar.map_zsmul_eq_zpow]
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, mul_comm]
      · intro n
        have e := (has_gamma1 (f (stdAddChar (v 1)))).expand_coeff N n
        rw [coeff_coe_powerSeries] at e
        dsimp only
        rw [(hp _).2 v hv hv₀, ← e, hf _ _ hv hv₀ rfl,
          ((weak_torsion hk hv).has.smul _).eq, HahnSeries.coeff_smul]
        simp [padFactor, mul_assoc]

/-! ## Bounded denominators -/

/-- Coefficients lie in a finitely generated ℤ-module. -/
def Small (s : ℂ⸨X⸩) : Prop := ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, s.coeff n ∈ L

variable {s t : ℂ⸨X⸩}

omit [Weighted] in section

lemma Over.small (hs : Over ⊥ s) : Small s := by
  refine ⟨ℤ ∙ (1 : ℂ), Submodule.fg_span_singleton _, fun n => ?_⟩
  obtain ⟨i, hi⟩ := Subring.mem_bot.mp (hs n)
  exact Submodule.mem_span_singleton.mpr ⟨i, by simp [hi]⟩

lemma Small.C (c : ℂ) : Small (HahnSeries.C c) := by
  refine ⟨ℤ ∙ c, Submodule.fg_span_singleton _, fun n => ?_⟩
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact Submodule.mem_span_singleton_self _
  · exact Submodule.zero_mem _

lemma Small.sub (hs : Small s) (ht : Small t) : Small (s - t) := by
  obtain ⟨L, h, m⟩ := hs
  obtain ⟨L', h', m'⟩ := ht
  refine ⟨_, h.sup h', fun n => ?_⟩
  rw [HahnSeries.coeff_sub]
  exact sub_mem (Submodule.mem_sup_left (m _)) (Submodule.mem_sup_right (m' _))

lemma Small.mul (hs : Small s) (ht : Small t) : Small (s * t) := by
  obtain ⟨L, h, m⟩ := hs
  obtain ⟨L', h', m'⟩ := ht
  refine ⟨_, h.mul h', fun n => ?_⟩
  rw [HahnSeries.coeff_mul]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.mul_mem_mul (m _) (m' _))

lemma smallClosed (N : ℕ) [NeZero N] :
    Closed (fun k f => Weak N k f ∧ Small (expansion N f)) where
  zero := by
    rw [HasExpansion.zero.eq]
    exact ⟨Weak.zero, by simpa using Small.C 0⟩
  sub := by
    rintro k f g ⟨hf, hs⟩ ⟨hg, ht⟩
    rw [(hf.has.sub hg.has).eq]
    exact ⟨hf.sub hg, hs.sub ht⟩
  mul := by
    rintro k l f g ⟨hf, hs⟩ ⟨hg, ht⟩
    rw [(hf.has.mul hg.has).eq]
    exact ⟨hf.mul hg, hs.mul ht⟩
  const c := by
    rw [(HasExpansion.C c).eq]
    exact ⟨Weak.const _, Small.C c⟩

end

lemma small_torsion (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Small (expansion N (torsion k v)) := by
  have ha : IsIntegral ℤ (stdAddChar (v 1)) :=
    .of_pow (NeZero.pos N) (by rw [char_pow]; exact isIntegral_one)
  let c := padFactor k (v 0).val (stdAddChar (v 1))
  refine ⟨_, (Submodule.fg_span_singleton c⁻¹).mul ha.fg_adjoin_singleton, fun n => ?_⟩
  obtain ⟨p, _, hp⟩ := torsion_coeff hk (v 0) n
  rw [← inv_mul_cancel_left₀ (padFactor_ne k hv) ((expansion N _).coeff n), ← hp v hv rfl]
  apply Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

lemma Weak.small {l : ℤ} {f : ℍ → ℂ} (hf : Weak N l f) : Small (expansion N f) :=
  ((smallClosed N).generate_torsion
    (fun _ _ h e => ⟨h.of_one, (e.level h).small⟩)
    (fun _ hk _ hv => ⟨weak_torsion hk hv, small_torsion hk hv⟩) hf).2

theorem WeakArithmetic.assemblyStep : WeakArithmetic where
  bounded f := by
    obtain ⟨L, h, m⟩ := (weak_gamma f).small
    refine ⟨_, h, fun n => ?_⟩
    rw [← coeff_coe_powerSeries, ← (has_gamma f).eq]
    exact m _

omit [Weighted] in section

private lemma common {M : Submodule ℤ ℂ} {L : Submodule ℤ ℂ} (hL : L.FG)
    (h : ∀ x ∈ L, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ M) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, d • x ∈ M := by
  induction L, hL using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d, hd, hm⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨d, hd, fun y hy => ?_⟩
    obtain ⟨i, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact M.smul_mem _ hm
  | sup L L' _ _ ih ih' =>
    obtain ⟨d, hd, hm⟩ := ih (fun x hx => h x (Submodule.mem_sup_left hx))
    obtain ⟨d', hd', hm'⟩ := ih' (fun x hx => h x (Submodule.mem_sup_right hx))
    refine ⟨d' * d, mul_ne_zero hd' hd, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_smul, smul_add, smul_add, smul_comm d' d b]
    exact add_mem (M.smul_mem _ (hm _ ha)) (M.smul_mem _ (hm' _ hb))

private theorem Small.common (hs : Small s) (S R : Subring ℂ)
    (h : ∀ x ∈ S, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ R) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ S → D * s.coeff i ∈ R := by
  obtain ⟨L, hL, m⟩ := hs
  obtain ⟨d, hd, hm⟩ := MCurve.common (M := R.toAddSubgroup.toIntSubmodule)
    (hL.of_le (S := L ⊓ S.toAddSubgroup.toIntSubmodule) inf_le_left)
    (fun x hx => h x hx.2)
  refine ⟨(d^2).toNat, by have := sq_pos_of_ne_zero hd; omega, fun i hi => ?_⟩
  rw [← Int.cast_natCast, ← zsmul_eq_mul, Int.toNat_of_nonneg (sq_nonneg _), sq, mul_smul]
  exact R.toAddSubgroup.toIntSubmodule.smul_mem _ (hm _ ⟨m i, hi⟩)

lemma Small.algebraic (hs : Small s) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ qbar → IsIntegral ℤ ((D:ℂ) * s.coeff i) := by
  apply hs.common qbar.toSubalgebra.toSubring (integralClosure ℤ ℂ).toSubring
  intro x hx
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact ((mem_algebraicClosure_iff.mp (show x ∈ qbar from hx)).restrictScalars ℤ).exists_integral_multiple

lemma Small.rational (hs : Small s) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ rats → D * s.coeff i ∈ (⊥ : Subring ℂ) := by
  apply hs.common
  intro x hx
  obtain ⟨q, rfl⟩ := mem_rats.mp hx
  refine ⟨q.den, by exact_mod_cast q.den_ne_zero, Subring.mem_bot.mpr ⟨q.num, ?_⟩⟩
  rw [zsmul_eq_mul, Int.cast_natCast]
  exact_mod_cast (Rat.den_mul_eq_num q).symm

lemma Small.good (hs : Small s) (hr : Over rats s) :
    ∃ D : ℕ, 0 < D ∧ Over (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring s := by
  obtain ⟨D, hd, hm⟩ := hs.rational
  refine ⟨D, hd, fun i => ?_⟩
  rw [← inv_mul_cancel_left₀ (show (D:ℂ) ≠ 0 by exact_mod_cast hd.ne') (s.coeff i)]
  exact mul_mem (show _ ∈ Algebra.adjoin ℤ _ from Algebra.subset_adjoin (by simp))
    ((bot_le : ⊥ ≤ (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring) (hm i (hr i)))

end

theorem assemblyStepBoundedDen : BoundedDen where
  bounded {N} _ _ f hf := by
    obtain ⟨D, hd, hm⟩ := (weak_gamma1 f).small.algebraic
    refine ⟨D, hd, fun n => ?_⟩
    have h := hm (N * n)
    rw [(has_gamma1 f).expand_coeff N, coeff_coe_powerSeries] at h
    exact h (hf n)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
