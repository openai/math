module

public import OAI.NumberTheory.Transcendence.Shared.Logs
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

import OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer

/-!
# Kummer cocycles of logarithms

We bundle logarithms of tuples of algebraic numbers; attach Kummer cocycles at each
finite level, with compatibility across levels; deduce joint openness in the independent,
finite, number field case (`LogData.exists_gal`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms


/-- An indexed family of complex logarithms of algebraic numbers in a given field. -/
structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i

namespace LogData

attribute [simp] exp_ell

variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)

theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property

@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)

@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)

/-- Chosen n-th roots. -/
def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩

theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl

@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)

@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]

theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp

theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩

/-- Kummer cocycle. -/
def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose

@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dite_eq_left rfl

theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dite_eq_right h]
  exact (L.exists_kum n σ i).choose_spec

theorem kum_eq_iff {n : ℕ} [NeZero n] (σ : GK K) (i : I) (a : ZMod n) :
    L.kum n σ i = a ↔ (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  rw [gal_root, mul_right_inj' (L.root_ne_zero n i), (injective_tateChar n).eq_iff]

@[simp] theorem kum_one (n : ℕ) : L.kum n 1 = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  exact funext fun i => (L.kum_eq_iff 1 i _).mpr (by simp)

theorem kum_mul (n : ℕ) (σ τ : GK K) :
    L.kum n (σ * τ) = L.kum n σ + (modCyc n σ).val • L.kum n τ := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff, Subgroup.coe_mul, AlgEquiv.mul_apply, gal_root, map_mul, gal_root,
      gal_tateChar, mul_assoc, Pi.add_apply, AddChar.map_add_eq_mul]
  rfl

theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]

theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))

/-- Trivial logarithms. -/
def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp

variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl

variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl

variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])

variable (I) in
@[simp] theorem zero_kum (n : ℕ) (σ : GK K) : (zero K I).kum n σ = 0 := by
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff]
  simp

/-- Finite-level Kummer-cyclotomic openness, uniform in the level. -/
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  have : IsAlgClosure (qPart K) qbar := ⟨inferInstance, inferInstance⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl

end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
