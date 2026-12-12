module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveExpansion
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL

/-!
# Weakly holomorphic modular forms

We use the principal congruence subgroup and impose Laurent expansion
after slashing by each element of SL₂(ℤ); i.e. at each cusp.
The finite-level slash action is written `act k γ f`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups Modular
open scoped Manifold

structure Weak (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  fixed : InvAt k Γ(N) f
  holo : MDiff f
  expansions (γ : SL(2, ℤ)) : Expands N (f ∣[k] γ)

variable {N M : ℕ} {Γ : Subgroup SL(2, ℤ)} {k l : ℤ} {f g : ℍ → ℂ}

def slashBundle (h : InvAt k Γ f) : SlashInvariantForm Γ k :=
  ⟨f, by
    rintro _ ⟨γ, hγ, rfl⟩
    exact h γ hγ⟩

lemma period_of_gamma (h : InvAt k Γ(N) f) : Period N f :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashBundle h)
    (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)

lemma period_of_gamma1 (h : InvAt k (Gamma1 N) f) : Period 1 f :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashBundle h)
    (by rw [strictPeriods_Gamma1, Nat.cast_one]; exact AddSubgroup.mem_zmultiples _)

lemma slash_weight_zero (f : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    (f ∣[(0 : ℤ)] γ) z = f (γ • z) := by simp [SL_slash_apply]

lemma one_slash (γ : SL(2, ℤ)) : (1 : ℍ → ℂ) ∣[(0 : ℤ)] γ = 1 := by
  funext z; rw [slash_weight_zero]; rfl

lemma inv_slash (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) :
    f⁻¹ ∣[-k] γ = (f ∣[k] γ)⁻¹ := by
  simpa only [zero_sub, one_div, one_slash] using div_slash_SL2 0 k γ 1 f

namespace Weak

lemma period (hf : Weak N k f) : Period N f := period_of_gamma hf.fixed

lemma slash (hf : Weak N k f) (γ : SL(2, ℤ)) : Weak N k (f ∣[k] γ) where
  fixed := hf.fixed.slash_SL γ
  holo := hf.holo.slash k γ
  expansions δ := by rw [← SlashAction.slash_mul]; exact hf.expansions _

lemma expands (hf : Weak N k f) : Expands N f := by
  simpa only [SlashAction.slash_one] using hf.expansions 1

lemma has (hf : Weak N k f) : HasExpansion N f (expansion N f) := hf.expands.has

lemma hasSum [NeZero N] (hf : Weak N k f) (z : ℍ) :
    LaurentSeries.HasSumAt (expansion N f) (q N z) (f z) :=
  hf.has.hasSum hf.period hf.holo z

lemma ext [NeZero N] (hf : Weak N k f) (hg : Weak N l g) (e : expansion N f = expansion N g) :
    f = g := by
  funext z
  exact (hf.hasSum z).unique (e.symm ▸ hg.hasSum z)

lemma zero : Weak N k 0 where
  fixed := .zero
  holo := mdifferentiable_const
  expansions _ := by rw [SlashAction.zero_slash]; exact HasExpansion.zero.expands

lemma one : Weak N 0 1 where
  fixed γ _ := one_slash γ
  holo := mdifferentiable_const
  expansions _ := by rw [one_slash]; exact HasExpansion.one.expands

lemma add (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f + g) where
  fixed := hf.fixed.add hg.fixed
  holo := hf.holo.add hg.holo
  expansions γ := by rw [SlashAction.add_slash]; exact (hf.expansions γ).add (hg.expansions γ)

lemma smul (hf : Weak N k f) (c : ℂ) : Weak N k (c • f) where
  fixed := hf.fixed.smul c
  holo := mdifferentiable_const.mul hf.holo
  expansions γ := by rw [SL_smul_slash]; exact (hf.expansions γ).smul _

lemma neg (hf : Weak N k f) : Weak N k (-f) := by simpa using hf.smul (-1)

lemma const (c : ℂ) : Weak N 0 (fun _ => c) := by
  convert! one.smul c
  simp

lemma sub (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Weak N k f) (hg : Weak N l g) : Weak N (k + l) (f * g) where
  fixed γ hγ := by rw [mul_slash_SL2, hf.fixed γ hγ, hg.fixed γ hγ]
  holo := hf.holo.mul hg.holo
  expansions γ := by rw [mul_slash_SL2]; exact (hf.expansions γ).mul (hg.expansions γ)

lemma pow (hf : Weak N k f) (n : ℕ) : Weak N (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using (one (N := N))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, Weak N k (f i)) :
    Weak N k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma cast (hf : Weak N k f) (e : k = l) : Weak N l f := e ▸ hf

lemma slash_level_one (hf : Weak 1 k f) (γ : SL(2, ℤ)) : f ∣[k] γ = f :=
  hf.fixed γ (mem_Gamma_one γ)

variable [NeZero N]

lemma inv (hf : Weak N k f) (hne : ∀ z, f z ≠ 0) : Weak N (-k) f⁻¹ where
  fixed γ hγ := by rw [inv_slash, hf.fixed γ hγ]
  holo := hf.holo.inv hne
  expansions γ := by rw [inv_slash]; exact (hf.expansions γ).inv

lemma div (hf : Weak N k f) (hg : Weak N l g) (hne : ∀ z, g z ≠ 0) :
    Weak N (k - l) (f / g) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul (hg.inv hne)

lemma zpow (hf : Weak N k f) (n : ℤ) (hne : ∀ z, f z ≠ 0) :
    Weak N (k * n) (f ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    convert! (hf.pow (n+1)).inv (fun z => pow_ne_zero _ (hne z)) using 1
    exact mul_neg k ((n+1 : ℕ) : ℤ)

lemma mkSlow (h : InvAt k Γ(N) f) (hd : MDiff f)
    (hs : ∀ γ : SL(2, ℤ), Slow (f ∣[k] γ)) : Weak N k f :=
  ⟨h, hd, fun γ => (hs γ).expands (period_of_gamma (h.slash_SL γ)) (hd.slash k γ)⟩

lemma level [NeZero M] (hf : Weak N k f) (h : InvAt k Γ(M) f) : Weak M k f :=
  mkSlow h hf.holo fun γ => (hf.expansions γ).slow

lemma mono [NeZero M] (hf : Weak N k f) (h : N ∣ M) : Weak M k f :=
  hf.level (hf.fixed.mono (gamma_le h))

lemma of_one (hf : Weak 1 k f) : Weak N k f := hf.mono (one_dvd N)

end Weak

/-! ## Matching Mathlib forms -/

def Bounded (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)

def Decays (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] γ)

open scoped ModularGroup

lemma leSL (Γ : Subgroup SL(2, ℤ)) : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
  rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩

def bundle (h : InvAt k Γ f) (hd : MDiff f) (hb : Bounded k f) : ModularForm Γ k :=
  ⟨slashBundle h, hd, fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (leSL Γ))).mpr
    fun γ _ => hb γ⟩

def bundleCusp (h : InvAt k Γ f) (hd : MDiff f) (hb : Decays k f) : CuspForm Γ k :=
  ⟨slashBundle h, hd, fun hc => (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (leSL Γ))).mpr
    fun γ _ => hb γ⟩

lemma Bounded.infty (hb : Bounded k f) : IsBoundedAtImInfty f := by
  simpa only [SlashAction.slash_one] using hb 1

lemma Decays.bounded (hb : Decays k f) : Bounded k f :=
  fun γ => (hb γ).isBoundedAtImInfty

lemma Bounded.weak [NeZero N] (hb : Bounded k f) (h : InvAt k Γ(N) f) (hd : MDiff f) :
    Weak N k f where
  fixed := h
  holo := hd
  expansions γ := (hasExpansion_qExpansion (period_of_gamma (h.slash_SL γ))
    (hd.slash k γ) (hb γ)).expands

section forms

variable {F : Type*} [FunLike F ℍ ℂ] {H : Subgroup (GL (Fin 2) ℝ)}

lemma fixed [SlashInvariantFormClass F Γ k] (f : F) : InvAt k Γ f :=
  fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

lemma bounded [ModularFormClass F H k] [H.IsArithmetic] (f : F) : Bounded k f :=
  fun γ => ModularFormClass.bdd_at_infty_slash f γ

lemma decays [CuspFormClass F H k] [H.IsArithmetic] (f : F) : Decays k f :=
  fun γ => CuspFormClass.zero_at_infty_slash f γ

lemma weak_level_one [ModularFormClass F 𝒮ℒ k] (f : F) : Weak 1 k f :=
  (bounded f).weak (fun γ _ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)
    (ModularFormClass.holo f)

lemma has_level_one [ModularFormClass F 𝒮ℒ k] (f : F) :
    HasExpansion 1 f (qExpansion 1 f) :=
  hasExpansion_one (weak_level_one f).period (ModularFormClass.holo f) (bounded f).infty

variable [NeZero N]

lemma weak_gamma [ModularFormClass F Γ(N) k] (f : F) : Weak N k f :=
  (bounded f).weak (fixed f) (ModularFormClass.holo f)

lemma weak_gamma1 [ModularFormClass F (Gamma1 N) k] (f : F) : Weak N k f :=
  (bounded f).weak ((fixed f).mono (gamma_le_gamma1 N)) (ModularFormClass.holo f)

lemma has_gamma [ModularFormClass F Γ(N) k] (f : F) :
    HasExpansion N f (qExpansion N f) :=
  hasExpansion_qExpansion (weak_gamma f).period (ModularFormClass.holo f) (bounded f).infty

lemma has_gamma1 [ModularFormClass F (Gamma1 N) k] (f : F) :
    HasExpansion 1 f (qExpansion 1 f) :=
  hasExpansion_one (period_of_gamma1 (fixed f)) (ModularFormClass.holo f) (bounded f).infty

end forms

def Weak.bundleOne (hf : Weak 1 k f) (hb : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k :=
  (bundle hf.fixed hf.holo (fun γ => by rw [hf.slash_level_one]; exact hb)).copy f rfl
    Gamma_one_coe_eq_SL.symm

def Weak.bundleOneCusp (hf : Weak 1 k f) (hb : IsZeroAtImInfty f) : CuspForm 𝒮ℒ k :=
  (bundleCusp hf.fixed hf.holo (fun γ => by rw [hf.slash_level_one]; exact hb)).copy f rfl
    Gamma_one_coe_eq_SL.symm

/-! ## Finite-level action -/

abbrev Deck (N : ℕ) := SL(2, ZMod N)

def rep (α : Deck N) : SL(2, ℤ) :=
  Classical.epsilon fun γ => red N γ = α

lemma red_rep (α : Deck N) : red N (rep α) = α :=
  Classical.epsilon_spec (SL2_surjective_mod _ _)

def act (k : ℤ) (α : Deck N) (f : ℍ → ℂ) : ℍ → ℂ :=
  f ∣[k] rep α

lemma act_mul (k l : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act (k + l) α (f * g) = act k α f * act l α g := mul_slash_SL2 ..

lemma act_div (k l : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act (k - l) α (f / g) = act k α f / act l α g := div_slash_SL2 ..

lemma act_add (k : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act k α (f + g) = act k α f + act k α g := SlashAction.add_slash ..

lemma act_sub (k : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act k α (f - g) = act k α f - act k α g := by
  unfold act; rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, sub_eq_add_neg]

lemma act_ne_zero (hf : ∀ z, f z ≠ 0) (k : ℤ) (α : Deck N) (z : ℍ) :
    act k α f z ≠ 0 := by
  rw [act, SL_slash_apply]
  exact mul_ne_zero (hf _) (zpow_ne_zero _ (denom_ne_zero _ z))

namespace Weak

lemma acted (hf : Weak N k f) (α : Deck N) : Weak N k (act k α f) :=
  hf.slash _

lemma act_red (hf : Weak N k f) (γ : SL(2, ℤ)) :
    act k (red N γ) f = f ∣[k] γ :=
  hf.fixed.congr_red (red_rep _)

lemma act_act (hf : Weak N k f) (α β : Deck N) :
    act k β (act k α f) = act k (α * β) f := by
  simpa only [map_mul, red_rep, SlashAction.slash_mul] using! (hf.act_red (rep α * rep β)).symm

lemma act_one (hf : Weak N k f) : act k (1 : Deck N) f = f := by
  simpa only [map_one, SlashAction.slash_one] using hf.act_red 1

end Weak

lemma Weak.trace [NeZero N] (hf : Weak N k f) :
    Weak 1 k (∑ α : Deck N, act k α f) := by
  apply (sum fun α _ => hf.acted α).level
  intro γ _
  rw [SlashAction.sum_slash]
  simp_rw [← (hf.acted _).act_red, hf.act_act]
  exact Equiv.sum_comp (Equiv.mulRight (red N γ)) (fun α => act k α f)

/-! ## Generation by separating forms -/

structure Closed (P : ℤ → (ℍ → ℂ) → Prop) : Prop where
  zero {k : ℤ} : P k 0
  sub {k : ℤ} {f g : ℍ → ℂ} : P k f → P k g → P k (f - g)
  mul {k l : ℤ} {f g : ℍ → ℂ} : P k f → P l g → P (k + l) (f * g)
  const (c : ℂ) : P 0 (fun _ => c)

namespace Closed

variable {P : ℤ → (ℍ → ℂ) → Prop}

lemma one (h : Closed P) : P 0 1 := h.const 1

lemma add (h : Closed P) (hf : P k f) (hg : P k g) : P k (f + g) := by
  simpa using h.sub hf (h.sub h.zero hg)

lemma smul (h : Closed P) (c : ℂ) (hf : P k f) : P k (c • f) :=
  zero_add k ▸ h.mul (h.const c) hf

lemma pow (h : Closed P) (hf : P k f) (n : ℕ) : P (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact h.mul ih hf

/-- If a putative generating family separates nonidentity deck transformations
(with invertible differences), generation follows from level one. -/
theorem generate (h : Closed P) [NeZero N]
    (base : ∀ k f, Weak 1 k f → P k f)
    (sep : ∀ α : Deck N, α ≠ 1 → ∃ l g, Weak N l g ∧ P l g ∧
      ∀ z, g z ≠ act l α g z)
    (hf : Weak N k f) : P k f := by
  -- Build a mask that still lets us use level-one traces.
  have mask (S : Finset (Deck N)) (hne : 1 ∉ S) :
      ∃ w : Deck N → ℍ → ℂ, w 1 = 1 ∧ (∀ α ∈ S, w α = 0) ∧
        ∀ k f, Weak N k f → P k (∑ β, w β * act k β f) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, rfl, by simp, fun k f hf => ?_⟩
      simpa only [one_mul] using base _ _ hf.trace
    | @insert α S _ ih =>
      simp only [Finset.mem_insert, not_or] at hne
      obtain ⟨w, one, zero, hw⟩ := ih hne.2
      obtain ⟨l, g, hg, pg, nz⟩ := sep α⁻¹ (by simpa using Ne.symm hne.1)
      let g' := act l α⁻¹ g
      let d := g - g'
      have hg' : Weak N l g' := hg.acted _
      have hd : Weak N l d := hg.sub hg'
      have dn : ∀ z, d z ≠ 0 := fun z => sub_ne_zero.mpr (nz z)
      refine ⟨fun β => w β * ((g - act l β g') / act l β d), ?_, ?_, fun k f hf => ?_⟩
      · dsimp only
        rw [one, hg'.act_one, hd.act_one, one_mul]
        exact funext fun z => div_self (dn z)
      · intro β hβ
        dsimp only
        rcases Finset.mem_insert.mp hβ with rfl | hβ
        · dsimp only [g']
          rw [hg.act_act, inv_mul_cancel, hg.act_one, sub_self, div_eq_mul_inv, zero_mul, mul_zero]
        · rw [zero β hβ, zero_mul]
      · -- Split using f/d and g' f/d.
        have h₁ := hf.div hd dn
        have p := h.sub (h.mul pg (hw _ _ h₁)) (hw _ _ (hg'.mul h₁))
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at p
        convert! p using 1
        · omega
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only
        rw [act_mul, act_div]
        simp only [div_eq_mul_inv]
        ring
  obtain ⟨w, one, zero, hw⟩ := mask (Finset.univ.erase 1) (by simp)
  have p := hw _ _ hf
  rw [Finset.sum_eq_single 1] at p
  · simpa only [one, one_mul, hf.act_one] using p
  · intro β _ hβ
    rw [zero β (by simp [hβ]), zero_mul]
  · simp

end Closed

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
