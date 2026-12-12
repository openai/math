module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform

/-!
# Variable-level cusp forms and slash

We give conveniences for re-leveling and slashing cusp forms; congruence level
always, but otherwise no newform or weight restriction. `Global k f` will mean
cuspidal of weight k at some congruence level, and `InvAt k Γ f` will separately
record slash invariance. This makes it easy to use arbitrary rational slashes
(the `SlashAction` on `G` here is scoped).
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

variable {N M : ℕ}

/-! ### Level -/

theorem gamma_le (h : N ∣ M) : Γ(M) ≤ Γ(N) := by
  intro γ hγ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Gamma_mem.mp hγ
  apply Gamma_mem.mpr
  let r := ZMod.castHom h (ZMod N)
  simpa using And.intro (congrArg r h₁) <|
    And.intro (congrArg r h₂) <| And.intro (congrArg r h₃) (congrArg r h₄)

theorem gamma1_le (h : N ∣ M) : Gamma1 M ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨h₁, h₂, h₃⟩ := (Gamma1_mem ..).mp hγ
  apply (Gamma1_mem ..).mpr
  let r := ZMod.castHom h (ZMod N)
  simpa using And.intro (congrArg r h₁) <|
    And.intro (congrArg r h₂) (congrArg r h₃)

theorem gamma0_le (h : N ∣ M) : Gamma0 M ≤ Gamma0 N := by
  intro γ hγ
  exact Gamma0_mem.mpr <| by
    simpa using congrArg (ZMod.castHom h (ZMod N)) (Gamma0_mem.mp hγ)

theorem gamma_le_gamma1 (N : ℕ) : Γ(N) ≤ Gamma1 N := by
  intro γ hγ
  obtain ⟨h₁, -, h₃, h₄⟩ := Gamma_mem.mp hγ
  exact (Gamma1_mem ..).mpr ⟨h₁, h₄, h₃⟩

/-- Testing congruence modulo N. -/
abbrev red (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem red_apply (N : ℕ) (γ : SL(2, ℤ)) (i j : Fin 2) :
    red N γ i j = (γ i j : ZMod N) := rfl

theorem gamma_of_red_eq {γ δ : SL(2, ℤ)} (h : red N γ = red N δ) :
    γ * δ⁻¹ ∈ Γ(N) := by
  change red N _ = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-! ### Slash by rational matrices -/

abbrev qsl : SL(2, ℤ) →* G :=
  Matrix.SpecialLinearGroup.mapGL ℚ

theorem qsl_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    (qsl γ).val i j = γ i j := rfl

theorem toReal_apply (A : G) (i j : Fin 2) :
    (toReal A).val i j = A.val i j := by
  change algebraMap ℚ ℝ _ = _
  exact eq_ratCast _ _

theorem toReal_qsl (γ : SL(2, ℤ)) :
    toReal (qsl γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  rw [toReal_apply, qsl_apply, Rat.cast_intCast]
  rfl

theorem toReal_det (A : G) : (toReal A).det.val = (A.det.val : ℝ) := by
  simp [Matrix.det_fin_two]

theorem qsl_det (γ : SL(2, ℤ)) : (qsl γ).det.val = 1 := by
  simp [qsl]

scoped instance : SlashAction ℤ G (ℍ → ℂ) :=
  monoidHomSlashAction toReal

variable {k : ℤ} {A : G} {f g : ℍ → ℂ}

theorem slash_qsl (k : ℤ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    f ∣[k] qsl γ = f ∣[k] γ := by
  change f ∣[k] toReal (qsl γ) = _
  rw [toReal_qsl]
  rfl

theorem slash_rat (k : ℤ) (f : ℍ → ℂ) (A : G) : f ∣[k] A = f ∣[k] toReal A := rfl

theorem toReal_pos (hA : 0 < A.det.val) : 0 < (toReal A).det.val := by
  rwa [toReal_det, Rat.cast_pos]

theorem sigma_apply (hA : 0 < A.det.val) (z : ℂ) : σ (toReal A) z = z := by
  rw [σ, ite_eq_left (toReal_pos hA)]
  rfl

theorem rat_smul_slash (hA : 0 < A.det.val) (k : ℤ) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] A = c • f ∣[k] A := by
  rw [slash_rat, slash_rat, smul_slash, sigma_apply hA]

theorem num_toReal (A : G) (z : ℂ) :
    num (toReal A) z = A.val 0 0 * z + A.val 0 1 := by
  simp only [num, toReal_apply, Complex.ofReal_ratCast]

theorem denom_toReal (A : G) (z : ℂ) :
    denom (toReal A) z = A.val 1 0 * z + A.val 1 1 := by
  simp only [denom, toReal_apply, Complex.ofReal_ratCast]

theorem rat_slash_apply (hA : 0 < A.det.val) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] A) z = f (toReal A • z) * (A.det.val : ℂ) ^ (k - 1) *
      denom (toReal A) z ^ (-k) := by
  rw [slash_rat, slash_apply, sigma_apply hA, abs_of_pos (toReal_pos hA),
    toReal_det, Complex.ofReal_ratCast]

/-! ### Slash levels -/

def Deeper (M N : ℕ) (A : G) : Prop :=
  ∀ γ ∈ Γ(M), ∃ δ ∈ Γ(N), A * qsl γ = qsl δ * A

theorem exists_deeper (N : ℕ) [NeZero N] (A : G) :
    ∃ M : ℕ, NeZero M ∧ Deeper M N A := by
  obtain ⟨M, hM, h⟩ := exists_Gamma_le_conj A N
  refine ⟨M, ⟨hM⟩, fun γ hγ => ?_⟩
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  exact ⟨δ, hδ, mul_inv_eq_iff_eq_mul.mp e.symm⟩

/-- A common deeper level (simultaneously for finitely many rational matrices). -/
theorem deepen {ι : Type*} [Finite ι] (N : ℕ) [NeZero N] (A : ι → G) :
    ∃ M : ℕ, NeZero M ∧ ∀ i, Deeper M N (A i) := by
  choose M hM h using fun i => exists_deeper N (A i)
  let := Fintype.ofFinite ι
  refine ⟨∏ i, M i, ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hM i).out⟩, ?_⟩
  exact fun i γ hγ => h i γ (gamma_le (Finset.dvd_prod_of_mem M (Finset.mem_univ _)) hγ)

def InvAt (k : ℤ) (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, f ∣[k] γ = f

variable {Γ Δ : Subgroup SL(2, ℤ)}

theorem invAt (f : CuspForm Γ k) : InvAt k Γ f :=
  fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

namespace InvAt

theorem mono (h : InvAt k Γ f) (hΓ : Δ ≤ Γ) : InvAt k Δ f :=
  fun γ hγ => h γ (hΓ hγ)

theorem qsl_slash (h : InvAt k Γ f) (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) :
    f ∣[k] qsl γ = f := (slash_qsl ..).trans (h γ hγ)

theorem congr (h : InvAt k Γ f) {γ δ : SL(2, ℤ)} (hγ : γ * δ⁻¹ ∈ Γ) :
    f ∣[k] γ = f ∣[k] δ := by
  symm
  calc
    _ = (f ∣[k] (γ * δ⁻¹)) ∣[k] δ := by rw [h _ hγ]
    _ = _ := by rw [← SlashAction.slash_mul, inv_mul_cancel_right]

theorem congr_red (h : InvAt k Γ(N) f) {γ δ : SL(2, ℤ)} (e : red N γ = red N δ) :
    f ∣[k] γ = f ∣[k] δ :=
  h.congr (gamma_of_red_eq e)

theorem zero : InvAt k Γ 0 :=
  fun _ _ => SlashAction.zero_slash _ _

theorem add (hf : InvAt k Γ f) (hg : InvAt k Γ g) : InvAt k Γ (f + g) :=
  fun γ hγ => by rw [SlashAction.add_slash, hf γ hγ, hg γ hγ]

theorem smul (hf : InvAt k Γ f) (a : ℂ) : InvAt k Γ (a • f) :=
  fun γ hγ => by rw [SL_smul_slash, hf γ hγ]

theorem neg (hf : InvAt k Γ f) : InvAt k Γ (-f) := by simpa using hf.smul (-1)
theorem sub (hf : InvAt k Γ f) (hg : InvAt k Γ g) : InvAt k Γ (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, InvAt k Γ (f i)) : InvAt k Γ (∑ i ∈ s, f i) :=
  fun γ hγ => by
    rw [SlashAction.sum_slash]
    exact Finset.sum_congr rfl (fun i hi => h i hi γ hγ)

theorem slash (hf : InvAt k Γ f)
    (h : ∀ γ ∈ Δ, ∃ δ ∈ Γ, A * qsl γ = qsl δ * A) :
    InvAt k Δ (f ∣[k] A) := by
  intro γ hγ
  obtain ⟨δ, hδ, e⟩ := h γ hγ
  rw [← slash_qsl, ← SlashAction.slash_mul, e, SlashAction.slash_mul, hf.qsl_slash δ hδ]

theorem slash_SL (hf : InvAt k Γ(N) f) (δ : SL(2, ℤ)) : InvAt k Γ(N) (f ∣[k] δ) := by
  rw [← slash_qsl]
  apply hf.slash
  intro γ hγ
  refine ⟨δ*γ*δ⁻¹, (Gamma_normal N).conj_mem γ hγ δ, ?_⟩
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_right]

end InvAt

/-! ### Cuspidality -/

open scoped ModularGroup Manifold

/-- A cusp form (variable congruence level). -/
structure Global (k : ℤ) (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  cusp {c : OnePoint ℝ} : IsCusp c 𝒮ℒ → c.IsZeroAt f k
  inv : ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f

open Subgroup.IsArithmetic

theorem of_arithmetic {H : Subgroup (GL (Fin 2) ℝ)} [H.IsArithmetic]
    (f : CuspForm H k) (h : ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f) :
    Global k f where
  holo := f.holo'
  cusp hc := f.zero_at_cusps' ((isCusp_iff_isCusp_SL2Z H).mpr hc)
  inv := h

theorem of_cusp (hΓ : IsCongruenceSubgroup Γ) (f : CuspForm Γ k) : Global k f := by
  have := hΓ.finiteIndex
  obtain ⟨N, hN, h⟩ := hΓ
  exact of_arithmetic f ⟨N, ⟨hN⟩, (invAt f).mono h⟩

theorem of_gamma [NeZero N] (f : CuspForm Γ(N) k) : Global k f :=
  of_cusp (Gamma_is_cong_sub N) f

theorem of_gamma1 [NeZero N] (f : CuspForm (Gamma1 N) k) : Global k f :=
  of_cusp (Gamma1_is_congruence N) f

namespace Global

/-- Bundle as a cusp form at a level at which it is invariant. -/
def bundle (h : Global k f) (hΓ : InvAt k Γ f) : CuspForm Γ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hΓ γ hγ
  holo' := h.holo
  zero_at_cusps' hc := h.cusp <| hc.mono <| by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨γ, rfl⟩

theorem coe_bundle (h : Global k f) (hΓ : InvAt k Γ f) :
    ⇑(h.bundle hΓ) = f := rfl

theorem common {ι : Type*} [Finite ι] {F : ι → ℍ → ℂ}
    (h : ∀ i, Global k (F i)) : ∃ N : ℕ, NeZero N ∧ ∀ i, InvAt k Γ(N) (F i) := by
  choose M hM hi using fun i => (h i).inv
  let := Fintype.ofFinite ι
  refine ⟨∏ i, M i, ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hM i).out⟩, ?_⟩
  exact fun i => (hi i).mono (gamma_le (Finset.dvd_prod_of_mem M (Finset.mem_univ _)))

theorem common₂ (hf : Global k f) (hg : Global k g) :
    ∃ N : ℕ, NeZero N ∧ InvAt k Γ(N) f ∧ InvAt k Γ(N) g := by
  obtain ⟨N, hN, h⟩ := common (k := k) (F := fun b => cond b f g) (by rintro (_|_) <;> assumption)
  exact ⟨N, hN, h true, h false⟩

theorem zero : Global k 0 := of_gamma (N := 1) (k := k) 0

theorem add (hf : Global k f) (hg : Global k g) : Global k (f + g) := by
  obtain ⟨N, hN, hf', hg'⟩ := hf.common₂ hg
  exact of_gamma (hf.bundle hf' + hg.bundle hg')

theorem smul (hf : Global k f) (a : ℂ) : Global k (a • f) := by
  obtain ⟨N, hN, hf'⟩ := hf.inv
  exact of_gamma (a • hf.bundle hf')

theorem neg (hf : Global k f) : Global k (-f) := by simpa using hf.smul (-1)
theorem sub (hf : Global k f) (hg : Global k g) : Global k (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Global k (f i)) : Global k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

open ConjAct
open scoped Pointwise in
theorem slash (hf : Global k f) (A : G) : Global k (f ∣[k] A) := by
  obtain ⟨N, hN, h⟩ := hf.inv
  obtain ⟨M, hM, d⟩ := exists_deeper N A
  have ar : (toConjAct (toReal A)⁻¹ • (Γ(N) : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    rw [← map_inv]
    exact Subgroup.IsArithmetic.conj _ A⁻¹
  exact of_arithmetic (CuspForm.translate (hf.bundle h) (toReal A)) ⟨M, hM, h.slash d⟩

theorem slash_SL (hf : Global k f) (γ : SL(2, ℤ)) : Global k (f ∣[k] γ) := by
  rw [← slash_qsl]
  exact hf.slash _

end Global

/-! ### Changing level -/

/-- Forget invariance. -/
def forgetLevel (h : Δ ≤ Γ) : CuspForm Γ k →ₗ[ℂ] CuspForm Δ k where
  toFun f := {
    toFun := f
    slash_action_eq' γ hγ := SlashInvariantFormClass.slash_action_eq f γ
      (Subgroup.map_mono h hγ)
    holo' := f.holo'
    zero_at_cusps' hc := f.zero_at_cusps' (hc.mono (Subgroup.map_mono h))
  }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Increase Γ₁ level. -/
def raise (h : N ∣ M) : CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 M) k :=
  forgetLevel (gamma1_le h)

theorem coe_raise (h : N ∣ M) (f : CuspForm (Gamma1 N) k) :
    ⇑(raise h f) = ⇑f := rfl

/-- At principal level. -/
def atGamma : CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm Γ(N) k :=
  forgetLevel (gamma_le_gamma1 N)

theorem coe_atGamma (f : CuspForm (Gamma1 N) k) : ⇑(atGamma f) = ⇑f := rfl

/-- Bundled slash on a deeper level. -/
def Deeper.slash [NeZero N] (h : Deeper M N A) (f : CuspForm Γ(N) k) :
    CuspForm Γ(M) k :=
  ((of_gamma f).slash A).bundle ((invAt f).slash h)

theorem Deeper.coe_slash [NeZero N] (h : Deeper M N A) (f : CuspForm Γ(N) k) :
    ⇑(h.slash f) = (f : ℍ → ℂ) ∣[k] A := rfl

/-- Bundled slash at principal level. -/
def slashSL [NeZero N] (γ : SL(2, ℤ)) : CuspForm Γ(N) k →ₗ[ℂ] CuspForm Γ(N) k where
  toFun f := ((of_gamma f).slash_SL γ).bundle ((invAt f).slash_SL γ)
  map_add' f g := DFunLike.coe_injective (SlashAction.add_slash k γ (⇑f) (⇑g))
  map_smul' a f := DFunLike.coe_injective (SL_smul_slash k γ f a)

theorem coe_slashSL [NeZero N] (γ : SL(2, ℤ)) (f : CuspForm Γ(N) k) :
    ⇑(slashSL γ f) = (f : ℍ → ℂ) ∣[k] γ := rfl

/-! ### Explicit matrices -/

open Matrix

theorem gl_val {m : Matrix (Fin 2) (Fin 2) ℚ} (h : m.det ≠ 0) :
    (gl m).val = m := by
  rw [gl, dite_eq_left h]
  rfl

theorem val_qsl (γ : SL(2, ℤ)) :
    (qsl γ).val = !![(γ 0 0 : ℚ), γ 0 1; γ 1 0, γ 1 1] :=
  Matrix.eta_fin_two _

theorem congr_two {α : Type*} {a b c d a' b' c' d' : α}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

def Bmat (a b d : ℚ) := gl !![a, b; 0, d]
def Umat (b : ℚ) := Bmat 1 b 1
def Vmat (n : ℕ) := Bmat n 0 1
def Zmat (a : ℚ) := Bmat a 0 a

section Upper
variable {a d : ℚ}

theorem val_B (h : 0 < a * d) (b : ℚ) : (Bmat a b d).val = !![a, b; 0, d] :=
  gl_val (by simpa using h.ne')

theorem det_B (h : 0 < a * d) (b : ℚ) : (Bmat a b d).det.val = a * d := by
  simp [val_B h]

theorem pos_B (h : 0 < a * d) (b : ℚ) : 0 < (Bmat a b d).det.val := by rwa [det_B h]

theorem smul_B (h : 0 < a * d) (b : ℚ) (z : ℍ) :
    ((toReal (Bmat a b d) • z : ℍ) : ℂ) = (a * (z : ℂ) + b) / d := by
  rw [coe_smul_of_det_pos (toReal_pos (pos_B h b)), num_toReal, denom_toReal, val_B h]
  simp

theorem slash_B (h : 0 < a * d) (k : ℤ) (f : ℍ → ℂ) (b : ℚ) (z : ℍ) :
    (f ∣[k] Bmat a b d) z = f (toReal (Bmat a b d) • z) * (a : ℂ) ^ (k-1) / d := by
  rw [rat_slash_apply (pos_B h b), denom_toReal, det_B h, val_B h]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul h.ne')
  simp only [of_apply, cons_val_zero, cons_val_one,
    Rat.cast_zero, zero_mul, zero_add, Rat.cast_mul]
  rw [mul_zpow, ← mul_assoc, mul_assoc _ ((d : ℂ) ^ _), ← zpow_add₀ hd,
    show k-1 + -k = -1 by omega, zpow_neg_one, div_eq_mul_inv]

end Upper

theorem val_Z {a : ℚ} (ha : a ≠ 0) : (Zmat a).val = !![a, 0; 0, a] :=
  val_B (mul_self_pos.mpr ha) _

theorem smul_Z {a : ℚ} (ha : a ≠ 0) (z : ℍ) : toReal (Zmat a) • z = z := by
  apply UpperHalfPlane.ext
  rw [Zmat, smul_B (mul_self_pos.mpr ha), Rat.cast_zero, add_zero]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast ha)

theorem slash_Z {a : ℚ} (ha : a ≠ 0) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] Zmat a = ((a : ℂ) ^ (k - 2)) • f := by
  funext z
  rw [Zmat, slash_B (mul_self_pos.mpr ha), ← Zmat, smul_Z ha,
    Pi.smul_apply, smul_eq_mul]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [show k-2 = (k-1)-1 by omega, zpow_sub₀ ha' (k-1), zpow_one]
  ring

theorem val_U (b : ℚ) : (Umat b).val = !![1, b; 0, 1] :=
  val_B (by simp) _

theorem det_U (b : ℚ) : (Umat b).det.val = 1 := by simp [val_U]
theorem pos_U (b : ℚ) : 0 < (Umat b).det.val := by rw [det_U]; exact one_pos

theorem smul_U (b : ℚ) (z : ℍ) :
    ((toReal (Umat b) • z : ℍ) : ℂ) = (z : ℂ) + b := by
  rw [Umat, smul_B (by simp)]
  simp

theorem slash_U (k : ℤ) (f : ℍ → ℂ) (b : ℚ) (z : ℍ) :
    (f ∣[k] Umat b) z = f (toReal (Umat b) • z) := by
  rw [Umat, slash_B (by simp)]
  simp

theorem U_zero : Umat 0 = 1 := by
  apply Units.ext
  rw [val_U, Units.val_one, one_fin_two]

theorem U_add (a b : ℚ) : Umat (a+b) = Umat a * Umat b := by
  apply Units.ext
  rw [Units.val_mul, val_U, val_U, val_U, mul_fin_two]
  simp [add_comm]

theorem U_neg (a : ℚ) : Umat (-a) = (Umat a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← U_add, neg_add_cancel, U_zero])

theorem qsl_T_zpow (n : ℤ) : qsl (ModularGroup.T ^ n) = Umat n := by
  apply Units.ext
  rw [val_qsl, ModularGroup.coe_T_zpow, val_U]
  simp

theorem T_zpow_mem (N : ℕ) (n : ℤ) : ModularGroup.T ^ n ∈ Gamma1 N := by
  simp [ModularGroup.coe_T_zpow]

theorem InvAt.slash_U_int (h : InvAt k (Gamma1 N) f) (n : ℤ) :
    f ∣[k] Umat n = f := by
  rw [← qsl_T_zpow]
  exact h.qsl_slash _ (T_zpow_mem ..)

section V
variable {n : ℕ}

private theorem vpos (hn : 0 < n) : 0 < (n : ℚ) * 1 := by positivity

theorem val_V (hn : 0 < n) : (Vmat n).val = !![(n:ℚ), 0; 0, 1] :=
  val_B (vpos hn) _

theorem det_V (hn : 0 < n) : (Vmat n).det.val = n := by simp [val_V hn]
theorem pos_V (hn : 0 < n) : 0 < (Vmat n).det.val := by rw [det_V hn]; positivity

theorem smul_V (hn : 0 < n) (z : ℍ) :
    ((toReal (Vmat n) • z : ℍ) : ℂ) = n * (z : ℂ) := by
  rw [Vmat, smul_B (vpos hn)]
  simp

theorem slash_V (hn : 0 < n) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] Vmat n) z = f (toReal (Vmat n) • z) * (n : ℂ)^(k - 1) := by
  rw [Vmat, slash_B (vpos hn)]
  simp

end V

section Fricke

theorem val_W (h : 0 < N) : (W N).val = !![(0:ℚ), -1; N, 0] :=
  gl_val (by simpa using h.ne')

theorem det_W (h : 0 < N) : (W N).det.val = N := by simp [val_W h]
theorem pos_W (h : 0 < N) : 0 < (W N).det.val := by rw [det_W h]; positivity

theorem smul_W (h : 0 < N) (z : ℍ) :
    ((toReal (W N) • z : ℍ) : ℂ) = -1 / (N * (z : ℂ)) := by
  rw [coe_smul_of_det_pos (toReal_pos (pos_W h)), num_toReal, denom_toReal, val_W h]
  simp

theorem W_eq (h : 0 < N) : W N = qsl ModularGroup.S * Vmat N := by
  apply Units.ext
  rw [val_W h, Units.val_mul, val_V h, val_qsl, ModularGroup.coe_S, mul_fin_two]
  simp

theorem W_mulV (hN : 0 < N) (hM : 0 < M) : W N * Vmat M = W (N*M) := by
  apply Units.ext
  rw [Units.val_mul, val_W hN, val_V hM, val_W (by positivity), mul_fin_two]
  simp

theorem W_mul_self (h : 0 < N) : W N * W N = Zmat (-N) := by
  apply Units.ext
  rw [Units.val_mul, val_W h, val_Z (neg_ne_zero.mpr (by positivity)), mul_fin_two]
  simp

theorem slash_W_twice (h : 0 < N) (k : ℤ) (f : ℍ → ℂ) :
    (f ∣[k] W N) ∣[k] W N = ((-N : ℂ) ^ (k - 2)) • f := by
  rw [← SlashAction.slash_mul, W_mul_self h, slash_Z (neg_ne_zero.mpr (by positivity)),
    Rat.cast_neg, Rat.cast_natCast]

/-- To exhibit `A = δ B` for `δ : SL` with specified entries, check
determinants of A and B agree, and the product identity. -/
theorem factor_qsl (a b c d : ℤ) {A B : G}
    (h : A.det.val = B.det.val)
    (e : A.val = !![(a:ℚ), b; c, d] * B.val) :
    ∃ δ : SL(2, ℤ), A = qsl δ * B ∧ δ.val = !![a, b; c, d] := by
  change A.val.det = B.val.det at h
  rw [e, Matrix.det_mul] at h
  let m := !![a, b; c, d]
  have em : m.map Int.cast = !![(a:ℚ), b; c, d] := Matrix.eta_fin_two _
  have md : (m.det : ℚ) = 1 := by
    rw [Int.cast_det, em]
    exact mul_right_cancel₀ B.det_ne_zero (h.trans (one_mul _).symm)
  let δ : SL(2, ℤ) := ⟨m, by exact_mod_cast md⟩
  refine ⟨δ, Units.ext ?_, rfl⟩
  rw [Units.val_mul, show (qsl δ).val = _ from em]
  exact e

theorem gamma0_dvd {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : (N : ℤ) ∣ γ 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)

theorem gamma0_ad {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * γ 1 1 = 1 := by
  have h := congrArg (fun t : ℤ => (t : ZMod N)) γ.property
  rw [Matrix.det_fin_two] at h
  simpa only [Int.cast_sub, Int.cast_mul, Gamma0_mem.mp hγ, mul_zero, sub_zero, Int.cast_one]
    using h

theorem gamma1_of_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (h : (γ 1 1 : ZMod N) = 1) : γ ∈ Gamma1 N := by
  exact (Gamma1_mem ..).mpr ⟨by simpa only [h, mul_one] using gamma0_ad hγ,
    h, Gamma0_mem.mp hγ⟩

theorem det_mul_qsl (A : G) (γ : SL(2, ℤ)) :
    (A * qsl γ).det.val = A.det.val := by
  rw [map_mul, Units.val_mul, qsl_det, mul_one]

theorem W_conj (h : 0 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ δ ∈ Gamma0 N, W N * qsl γ = qsl δ * W N ∧ δ 1 1 = γ 0 0 := by
  obtain ⟨x, hx⟩ := gamma0_dvd hγ
  obtain ⟨δ, e, d⟩ := factor_qsl (γ 1 1) (-x) (-N * γ 0 1) (γ 0 0) (det_mul_qsl (W N) γ) (by
    rw [Units.val_mul, val_W h, val_qsl, mul_fin_two, mul_fin_two, hx]
    push_cast
    apply congr_two <;> ring)
  refine ⟨δ, Gamma0_mem.mpr ?_, e, ?_⟩ <;> rw [d] <;> simp

theorem W_conj1 (h : 0 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ δ ∈ Gamma1 N, W N * qsl γ = qsl δ * W N := by
  obtain ⟨δ, hδ, e, d⟩ := W_conj h (Gamma1_in_Gamma0 N hγ)
  exact ⟨δ, gamma1_of_gamma0 hδ (by rw [d]; exact ((Gamma1_mem ..).mp hγ).1), e⟩

theorem InvAt.slash_W (hf : InvAt k (Gamma1 N) f) (h : 0 < N) :
    InvAt k (Gamma1 N) (f ∣[k] W N) :=
  hf.slash fun _ => W_conj1 h

/-- Fricke slash on cusp forms at level Γ₁(N). -/
def frickeSlash (N : ℕ) [NeZero N] (k : ℤ) :
    CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 N) k where
  toFun f := ((of_gamma1 f).slash (W N)).bundle ((invAt f).slash_W (NeZero.pos N))
  map_add' _ _ := DFunLike.coe_injective (SlashAction.add_slash k (W N) _ _)
  map_smul' a f := DFunLike.coe_injective (rat_smul_slash (pos_W (NeZero.pos N)) k f a)

theorem coe_frickeSlash [NeZero N] (f : CuspForm (Gamma1 N) k) :
    ⇑(frickeSlash N k f) = (f : ℍ → ℂ) ∣[k] W N := rfl

theorem slash_W_preimage (h : 0 < N) (k : ℤ) (f : ℍ → ℂ) :
    (((-N : ℂ) ^ (k-2))⁻¹ • (f ∣[k] W N)) ∣[k] W N = f := by
  rw [rat_smul_slash (pos_W h), slash_W_twice h,
    inv_smul_smul₀ (zpow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast h.ne' : (N : ℂ) ≠ 0)))]

theorem frickeSlash_surjective (N : ℕ) [NeZero N] (k : ℤ) :
    Function.Surjective (frickeSlash N k) :=
  fun f => ⟨((-N : ℂ) ^ (k-2))⁻¹ • frickeSlash N k f,
    DFunLike.coe_injective (slash_W_preimage (NeZero.pos N) k f)⟩

theorem InvAt.slash_V (hf : InvAt k (Gamma1 N) f) (hN : 0 < N) (hM : 0 < M) :
    InvAt k (Gamma1 (N*M)) (f ∣[k] Vmat M) := by
  rw [← slash_W_preimage hN k f, ← SlashAction.slash_mul, W_mulV hN hM]
  exact (((hf.slash_W hN).smul _).mono (gamma1_le (dvd_mul_right ..))).slash_W
    (Nat.mul_pos hN hM)

end Fricke

end OAI.NumberTheory.Transcendence.MixedTate.Modular
