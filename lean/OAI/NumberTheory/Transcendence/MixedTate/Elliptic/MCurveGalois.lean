module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# Galois action

Conjugation on Laurent coefficients at the standard cusp determines
a weak form, with prescribed coefficients at every cusp via twisting
by the cyclotomic character. Indeed it suffices to check on generators.
Boundedness and decay at all cusps are preserved, and we descend
modular forms and cusp forms of Γ₁ level.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix

/-! ## Twist -/

variable {N : ℕ}

def diag (u : (ZMod N)ˣ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  Matrix.diagonal ![1, u.val]

lemma diag_inv (u : (ZMod N)ˣ) : diag u * diag u⁻¹ = 1 := by
  rw [diag, diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i; fin_cases i <;> simp

lemma inv_diag (u : (ZMod N)ˣ) : diag u⁻¹ * diag u = 1 := by
  simpa using diag_inv u⁻¹

def twisted (u : (ZMod N)ˣ) (α : Deck N) : Deck N :=
  ⟨diag u⁻¹ * α.val * diag u, by
    rw [Matrix.det_mul, Matrix.det_mul, α.property, mul_one, ← Matrix.det_mul,
      inv_diag, Matrix.det_one]⟩

lemma twisted_inv (u : (ZMod N)ˣ) (α : Deck N) :
    twisted u⁻¹ (twisted u α) = α := by
  apply Subtype.ext
  simp only [twisted, inv_inv]
  rw [← mul_assoc, ← mul_assoc, diag_inv, one_mul, mul_assoc, diag_inv, mul_one]

def twist (u : (ZMod N)ˣ) : Equiv.Perm (Deck N) where
  toFun := twisted u
  invFun := twisted u⁻¹
  left_inv := twisted_inv u
  right_inv α := by simpa using twisted_inv u⁻¹ α

lemma twist_val (u : (ZMod N)ˣ) (α : Deck N) :
    (twist u α).val = diag u⁻¹ * α.val * diag u := rfl

lemma twist_eq (u : (ZMod N)ˣ) (α β : Deck N) :
    twist u α = β ↔ α.val * diag u = diag u * β.val := by
  constructor
  · rintro rfl; rw [twist_val, ← mul_assoc, ← mul_assoc, diag_inv, one_mul]
  · intro h
    apply Subtype.ext
    rw [twist_val, mul_assoc, h, ← mul_assoc, inv_diag, one_mul]

lemma twist_one (u : (ZMod N)ˣ) : twist u 1 = 1 := by
  rw [twist_eq]; simp

lemma twist_a (u : (ZMod N)ˣ) (α : Deck N) : (twist u α).val 0 0 = α.val 0 0 := by
  simp [twist_val, diag]

lemma twist_d (u : (ZMod N)ˣ) (α : Deck N) : (twist u α).val 1 1 = α.val 1 1 := by
  simp [twist_val, diag]
  rw [mul_right_comm, Units.inv_mul, one_mul]

lemma twist_b (u : (ZMod N)ˣ) (α : Deck N) : (twist u α).val 0 1 = α.val 0 1 * u.val := by
  simp [twist_val, diag]

lemma twist_c (u : (ZMod N)ˣ) (α : Deck N) : (twist u α).val 1 0 = u⁻¹.val * α.val 1 0 := by
  simp [twist_val, diag]

variable {v : Row N}

lemma diag_ne (hv : v ≠ 0) (u : (ZMod N)ˣ) : v ᵥ* diag u ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.vecMul_one v, ← diag_inv u, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

lemma diag_zero (u : (ZMod N)ˣ) : (v ᵥ* diag u) 0 = v 0 := by
  simp [diag, Matrix.vecMul_diagonal]

lemma diag_one (u : (ZMod N)ˣ) : (v ᵥ* diag u) 1 = v 1 * u.val := by
  simp [diag, Matrix.vecMul_diagonal]

variable [NeZero N]
open ZMod (stdAddChar)

def cyc (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : (ZMod N)ˣ :=
  modularCyclotomicCharacter ℂ (char_primitive N).card_rootsOfUnity σ

lemma cyc_unique (σ : ℂ ≃+* ℂ) (u : (ZMod N)ˣ)
    (h : ∀ z : ℂ, z ^ N = 1 → σ z = z ^ (u : ZMod N).val) : u = cyc N σ :=
  Units.ext (modularCyclotomicCharacter.unique _ _ _ fun _ hz =>
    h _ ((mem_rootsOfUnity' _ _).mp hz))

lemma cyc_root (σ : ℂ ≃+* ℂ) (b : ZMod N) :
    σ (stdAddChar b) = stdAddChar (b * (cyc N σ).val) := by
  calc
    _ = stdAddChar b ^ (cyc N σ).val.val := modularCyclotomicCharacter.spec _ _ _
      (rootsOfUnity.mkOfPowEq _ (char_pow b)).property
    _ = _ := by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val, mul_comm]

/-! ## Applying an automorphism to coefficients -/

def auto (σ : ℂ ≃+* ℂ) : ℂ⸨X⸩ →+* ℂ⸨X⸩ := mapHom (σ : ℂ →+* ℂ)

lemma auto_coeff (σ : ℂ ≃+* ℂ) (s : ℂ⸨X⸩) (n : ℤ) :
    (auto σ s).coeff n = σ (s.coeff n) := coeff_mapHom _ _ _

lemma rats_iff_fixed (z : ℂ) : z ∈ rats ↔ ∀ σ : ℂ ≃+* ℂ, σ z = z := by
  constructor
  · intro h σ
    obtain ⟨r, rfl⟩ := mem_rats.mp h
    exact map_ratCast σ r
  · intro h
    exact (Fields.fixed_iff ℚ z).mp (fun σ => h σ.toRingEquiv)

lemma rats_iff_auto {s : ℂ⸨X⸩} : Over rats s ↔ ∀ σ, auto σ s = s := by
  constructor
  · intro h σ
    ext n
    rw [auto_coeff]
    exact (rats_iff_fixed _).mp (h n) σ
  · intro h n
    rw [rats_iff_fixed]
    exact fun σ => by rw [← auto_coeff, h]

lemma auto_orderTop (σ : ℂ ≃+* ℂ) (s : ℂ⸨X⸩) : (auto σ s).orderTop = s.orderTop := by
  refine eq_of_forall_le_iff (fun i => ?_)
  simp [HahnSeries.le_orderTop_iff_forall, auto_coeff]

open Polynomial in
lemma auto_torsion [Weighted] (σ : ℂ ≃+* ℂ) {k : ℕ} (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    auto σ (expansion N (torsion k v)) =
      expansion N (torsion k (v ᵥ* diag (cyc N σ))) := by
  ext n
  rw [auto_coeff]
  obtain ⟨p, -, hp⟩ := torsion_coeff hk (v 0) n
  have e := hp _ (diag_ne hv (cyc N σ)) (diag_zero _)
  rw [diag_one, ← cyc_root] at e
  have h : ∀ z, aeval (σ z) p = σ (aeval z p) :=
    fun z => aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom z p
  have h' (m) (z) : padFactor k m (σ z) = σ (padFactor k m z) := by
    simp [padFactor, apply_ite σ, map_ofNat]
  rw [h, hp v hv rfl, map_mul, h'] at e
  exact mul_left_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr (padFactor_ne k hv)) e

/-! ## Conjugation theorem -/

def cuspExp (k : ℤ) (α : Deck N) (f : ℍ → ℂ) : ℂ⸨X⸩ :=
  expansion N (act k α f)

variable {k l : ℤ} {f g : ℍ → ℂ}

lemma Weak.cuspExp_sub (hf : Weak N k f) (hg : Weak N k g) (α : Deck N) :
    cuspExp k α (f - g) = cuspExp k α f - cuspExp k α g := by
  rw [cuspExp, act_sub]
  exact ((hf.acted α).has.sub (hg.acted α).has).eq

lemma Weak.cuspExp_mul (hf : Weak N k f) (hg : Weak N l g) (α : Deck N) :
    cuspExp (k+l) α (f*g) = cuspExp k α f * cuspExp l α g := by
  rw [cuspExp, act_mul]
  exact ((hf.acted α).has.mul (hg.acted α).has).eq

lemma cuspExp_zero (k : ℤ) (α : Deck N) : cuspExp k α 0 = 0 := by
  rw [cuspExp, act, SlashAction.zero_slash, HasExpansion.zero.eq]

omit [NeZero N] in
lemma Weak.cuspExp_level (hf : Weak 1 k f) (α : Deck N) :
    cuspExp k α f = expansion N f := by
  rw [cuspExp, act, hf.slash_level_one]

lemma cuspExp_const (α : Deck N) (c : ℂ) :
    cuspExp 0 α (fun _ => c) = HahnSeries.C c := by
  rw [(Weak.const c).cuspExp_level, (HasExpansion.C c).eq]

structure Conjugates (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (k : ℤ) (f g : ℍ → ℂ) : Prop where
  left : Weak N k f
  right : Weak N k g
  rule (α : Deck N) : auto σ (cuspExp k α f) = cuspExp k (twist (cyc N σ) α) g

theorem Weak.exists_conjugate [Weighted] (hf : Weak N k f) (σ : ℂ ≃+* ℂ) :
    ∃ g, Conjugates N σ k f g := by
  have hc : Closed (fun k f => ∃ g, Conjugates N σ k f g) := {
    zero := ⟨0, .zero, .zero, by simp [cuspExp_zero]⟩
    sub := by
      rintro k f g ⟨_, h⟩ ⟨_, h'⟩
      refine ⟨_, h.left.sub h'.left, h.right.sub h'.right, fun α => ?_⟩
      rw [h.left.cuspExp_sub h'.left, h.right.cuspExp_sub h'.right,
        map_sub, h.rule, h'.rule]
    mul := by
      rintro k l f g ⟨_, h⟩ ⟨_, h'⟩
      refine ⟨_, h.left.mul h'.left, h.right.mul h'.right, fun α => ?_⟩
      rw [h.left.cuspExp_mul h'.left, h.right.cuspExp_mul h'.right,
        map_mul, h.rule, h'.rule]
    const := fun c => ⟨_, .const c, .const (σ c), fun α => by
      rw [cuspExp_const, cuspExp_const]; exact mapHom_C _ _⟩ }
  refine hc.generate_torsion ?_ ?_ hf
  · intro l g hg hr
    refine ⟨g, hg.of_one, hg.of_one, fun α => ?_⟩
    rw [hg.cuspExp_level, hg.cuspExp_level]
    exact rats_iff_auto.mp (fun n => (bot_le : ⊥ ≤ rats) (hr.level hg n)) σ
  · intro l hl v hv
    refine ⟨_, weak_torsion hl hv, weak_torsion hl (diag_ne hv (cyc N σ)), fun α => ?_⟩
    rw [cuspExp, cuspExp, act_torsion hl, act_torsion hl,
      auto_torsion σ hl (deck_ne hv α), Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      (twist_eq _ _ _).mp rfl]

variable {σ : ℂ ≃+* ℂ}

lemma Conjugates.infinity (h : Conjugates N σ k f g) :
    auto σ (expansion N f) = expansion N g := by
  simpa only [twist_one, cuspExp, h.left.act_one, h.right.act_one] using h.rule 1

lemma Weak.conjugates_self [Weighted] (hf : Weak N k f) (hr : Over rats (expansion N f))
    (σ : ℂ ≃+* ℂ) : Conjugates N σ k f f := by
  obtain ⟨g, h⟩ := hf.exists_conjugate σ
  have := hf.ext h.right ((rats_iff_auto.mp hr σ).symm.trans h.infinity)
  subst g; exact h

def Matches (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (γ δ : SL(2, ℤ)) : Prop :=
  twist (cyc N σ) (red N γ) = red N δ

lemma matches_exists (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (δ : SL(2, ℤ)) :
    ∃ γ, Matches N σ γ δ :=
  ⟨rep ((twist (cyc N σ)).symm (red N δ)), by
    rw [Matches, red_rep, Equiv.apply_symm_apply]⟩

variable {γ δ : SL(2, ℤ)}

omit [NeZero N] in
lemma gamma1_dev : γ ∈ Gamma1 N ↔
    (red N γ).val 0 0 = 1 ∧ (red N γ).val 1 1 = 1 ∧ (red N γ).val 1 0 = 0 :=
  Gamma1_mem ..

lemma Matches.gamma1 (h : Matches N σ γ δ) (hδ : δ ∈ Gamma1 N) : γ ∈ Gamma1 N := by
  rw [gamma1_dev, ← h, twist_a, twist_d, twist_c, Units.mul_right_eq_zero] at hδ
  exact gamma1_dev.mpr hδ

namespace Conjugates

lemma slash (h : Conjugates N σ k f g) (e : Matches N σ γ δ) :
    auto σ (expansion N (f ∣[k] γ)) = expansion N (g ∣[k] δ) := by
  rw [← h.left.act_red, ← h.right.act_red, ← e]
  exact h.rule _

lemma gamma1 (h : Conjugates N σ k f g) (hf : InvAt k (Gamma1 N) f) :
    InvAt k (Gamma1 N) g := by
  intro δ hδ
  obtain ⟨γ, e⟩ := matches_exists N σ δ
  exact (h.right.slash δ).ext h.right (by rw [← h.slash e, hf γ (e.gamma1 hδ), h.infinity])

lemma bounded (h : Conjugates N σ k f g) (hf : Bounded k f) : Bounded k g := by
  intro δ
  obtain ⟨γ, e⟩ := matches_exists N σ δ
  rw [(h.right.slash δ).has.bounded_iff, ← h.slash e, auto_orderTop,
    ← (h.left.slash γ).has.bounded_iff]
  exact hf γ

lemma decays (h : Conjugates N σ k f g) (hf : Decays k f) : Decays k g := by
  intro δ
  obtain ⟨γ, e⟩ := matches_exists N σ δ
  rw [(h.right.slash δ).has.zero_iff, ← h.slash e, auto_orderTop,
    ← (h.left.slash γ).has.zero_iff]
  exact hf γ

lemma classicalQ (h : Conjugates N σ k f g) (hf : InvAt k (Gamma1 N) f)
    (hb : Bounded k f) : QConjugates σ N k f g := by
  constructor
  · have h₁ := hasExpansion_one (period_of_gamma1 hf) h.left.holo hb.infty
    have h₂ := hasExpansion_one (period_of_gamma1 (h.gamma1 hf)) h.right.holo
      (h.bounded hb).infty
    intro n
    rw [← coeff_coe_powerSeries, ← coeff_coe_powerSeries,
      ← h₂.expand_coeff N, ← h₁.expand_coeff N, ← h.infinity, auto_coeff]
  · intro u hu D γ δ e n
    have he : Matches N σ γ δ := by
      rw [Matches, ← cyc_unique σ u hu, twist_eq]
      exact e
    have h₁ := hasExpansion_qExpansion (h.left.slash γ).period
      (h.left.slash γ).holo (hb γ)
    have h₂ := hasExpansion_qExpansion (h.right.slash δ).period
      (h.right.slash δ).holo (h.bounded hb δ)
    rw [← coeff_coe_powerSeries, ← coeff_coe_powerSeries,
      ← h₁.eq, ← h₂.eq, ← h.slash he, auto_coeff]

end Conjugates

/-! ## Descent -/

lemma conjugate_modular [Weighted] (σ : ℂ ≃+* ℂ) (f : ModularForm (Gamma1 N) k) :
    ∃ g : ModularForm (Gamma1 N) k, QConjugates σ N k f g := by
  obtain ⟨g, h⟩ := (weak_gamma1 f).exists_conjugate σ
  exact ⟨bundle (h.gamma1 (fixed f)) h.right.holo (h.bounded (bounded f)),
    h.classicalQ (fixed f) (bounded f)⟩

lemma conjugate_cusp [Weighted] (σ : ℂ ≃+* ℂ) (f : CuspForm (Gamma1 N) k) :
    ∃ g : CuspForm (Gamma1 N) k, QConjugates σ N k f g := by
  obtain ⟨g, h⟩ := (weak_gamma1 f).exists_conjugate σ
  exact ⟨bundleCusp (h.gamma1 (fixed f)) h.right.holo (h.decays (decays f)),
    h.classicalQ (fixed f) (bounded f)⟩

private lemma descend {F : Type*} [FunLike F ℍ ℂ] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [ModularFormClass F (Gamma1 N) k]
    (zero : ⇑(0:F) = 0)
    (add : ∀ f g : F, ⇑(f+g) = ⇑f + ⇑g)
    (smul : ∀ (c : ℂ) (f : F), ⇑(c • f) = c • ⇑f)
    (h : ∀ σ (f : F), ∃ g : F, QConjugates σ N k f g) :
    Submodule.span ℂ {f : F | ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤ := by
  let a (n : ℕ) : Module.Dual ℂ F := {
    toFun f := (qExpansion 1 f).coeff n
    map_add' _ _ := by rw [add, ModularForm.qExpansion_add one_pos (one_period N), map_add]
    map_smul' _ _ := by rw [smul, ModularForm.qExpansion_smul one_pos (one_period N),
      map_smul, RingHom.id_apply] }
  have ext (f : F) (hf : ∀ n, a n f = 0) : f = 0 := by
    apply DFunLike.coe_injective
    rw [zero, ← qExpansion_eq_zero_iff one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_period N))
      (weak_gamma1 f).holo (bounded f).infty]
    ext n; rw [map_zero]; exact hf n
  have fix (σ : ℂ ≃+* ℂ) (f : F) : ∃ g, ∀ n, σ (a n f) = a n g := by
    obtain ⟨g, h⟩ := h σ f
    exact ⟨g, fun n => (h.1 n).symm⟩
  apply top_unique
  rw [← span_fixed_coordinates (fun σ : ℂ ≃+* ℂ => ↑σ) a ext fix]
  exact Submodule.span_mono fun f hf n => mem_rats.mp ((rats_iff_fixed _).mpr
    (fun σ => hf σ n))

theorem assemblyStepQGalois [Weighted] : QGalois where
  modular := conjugate_modular
  cusp := conjugate_cusp
  span N _ k := by
    have := finiteDim_ModularForm (Gamma1 N) k
    exact descend rfl (fun _ _ => rfl) (fun _ _ => rfl) conjugate_modular
  span_cusp N _ k := by
    have := finiteDim_CuspForm (Gamma1 N) k
    exact descend rfl (fun _ _ => rfl) (fun _ _ => rfl) conjugate_cusp

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
