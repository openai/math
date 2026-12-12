module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPBasic
public import OAI.NumberTheory.Transcendence.Exponential.Headline
public import OAI.NumberTheory.Transcendence.Exponential.ME.Spec
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Several exponentials and descent by conjugation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.EP

open Complex IntermediateField Set
open scoped Real ComplexConjugate

theorem ExpGrading.assemblyStep (h : ME.LindemannWeierstrass) : ExpGrading := by
  change LinearIndependent qbar (fun z : qbar => exp z) at h
  constructor
  · intro x hx y hy e
    rw [← mclass_exp, ← mclass_exp] at e
    obtain ⟨c,hc⟩ := (mclass_eq_mul (exp_ne_zero x) (exp_ne_zero y)).mp e
    by_contra ne
    apply h.notMem_span ⟨x,hx⟩
    dsimp
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨y,hy⟩,
      fun e => ne (congrArg Subtype.val e.symm), rfl⟩)
  · let S : Submonoid ℂ :=
      { carrier := range (fun z : qbar => exp z)
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y, by simp [exp_add]⟩ }
    apply MonomialFree.of_li_in S
    · rintro _ ⟨x,hx,rfl⟩
      exact Submodule.subset_span ⟨_, ⟨⟨x,hx⟩,rfl⟩, mclass_exp x⟩
    intro ι x hm hi _
    choose a ha using hm
    rw [show x = (fun z : qbar => exp z) ∘ a from (funext ha).symm]
    exact h.comp _ (fun i j e => hi (by simp only [Function.comp_apply, ← ha, e]))

section

variable {A B : Submodule ℚ ℂ} {t β : ℂ} {ι : Type} {x : ι → ℂ}

theorem expField_acl (B) : (expField B).acl = mField qbar (expSpace B) := by
  rw [expField, ← mField_span, image_image, show (fun t => mclass (exp t)) = MClass.exp from
      funext mclass_exp, ← Submodule.map_span, Submodule.span_eq]
  rfl

theorem expField_span (hx : Submodule.span ℚ (range x) = B) :
    (expField B).acl = (adjoin qbar (range (exp ∘ x))).acl := by
  rw [expField_acl, expSpace, ← hx, Submodule.map_span, ← range_comp,
    ← mField_span_range, ← Function.comp_assoc, show mclass ∘ exp = MClass.exp from
      funext mclass_exp]

theorem expField_conj (h : MapsTo (⇑(starRingEnd ℂ)) A B) :
    MapsTo (⇑(starRingEnd ℂ)) (expField A) (expField B) := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact subset_adjoin qbar _ ⟨_, h ha, exp_conj a⟩
  | algebraMap x => exact (expField B).algebraMap_mem ⟨_, qbar_conj x.2⟩
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv _ _ hx => rw [map_inv₀]; exact (expField B).inv_mem hx

variable [ExpGrading]

theorem expField_inf (hA : (A : Set ℂ) ⊆ qbar) (hB : (B : Set ℂ) ⊆ qbar) :
    (expField (A ⊓ B)).acl = (expField A).acl ⊓ (expField B).acl := by
  have e : expSpace (A ⊓ B) = expSpace A ⊓ expSpace B := by
    refine le_antisymm (le_inf (Submodule.map_mono inf_le_left)
      (Submodule.map_mono inf_le_right)) ?_
    rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    exact ⟨x, ⟨hx, (ExpGrading.inj (hB hy) (hA hx) he) ▸ hy⟩, rfl⟩
  rw [expField_acl, expField_acl, expField_acl, e]
  exact (ExpGrading.free.mono
    (sup_le (Submodule.map_mono hA) (Submodule.map_mono hB))).mField_inf

theorem descent [CMTheory] (hB : (B : Set ℂ) ⊆ qbar) (ht : t ∈ C) :
    IsAlgebraic (expField B) t ↔ IsAlgebraic (expField (common B)) t := by
  let c := Complex.conjAe.restrictScalars ℚ
  let A := B.comap c.toLinearMap
  have hA : (A : Set ℂ) ⊆ qbar := fun z hz =>
    (map_mem_algebraicClosure_iff c.toAlgHom).mp (hB hz)
  rw [← mem_acl, ← mem_acl, show common B = B ⊓ A from rfl, expField_inf hB hA]
  refine ⟨fun hm => ⟨hm, ?_⟩, fun h => h.1⟩
  change t ∈ (expField A).acl
  rw [mem_acl, ← mclass_mem_alg, ← conj_class ht.2, mclass_mem_alg, ← mem_acl]
  change c.toAlgHom t ∈ ((expField A).restrictScalars ℚ).acl
  change t ∈ ((expField B).restrictScalars ℚ).acl at hm
  refine acl_mono ?_ ((map_mem_acl c.toAlgHom).mpr hm)
  rw [map_le_iff_le_comap]
  apply expField_conj
  intro z hz
  change conj (conj z) ∈ B
  rwa [starRingEnd_self_apply]

theorem exp_ai (hB : (B : Set ℂ) ⊆ qbar) (hx : Submodule.span ℚ (range x) ≤ B)
    (hi : LinearIndependent ℚ x) : AlgebraicIndependent qbar (exp ∘ x) := by
  apply ExpGrading.free
  · intro i
    rw [Function.comp_apply, mclass_exp]
    exact ⟨_, hB (hx (Submodule.subset_span (mem_range_self i))), rfl⟩
  rw [← Function.comp_assoc, show mclass ∘ exp = MClass.exp from funext mclass_exp]
  apply hi.map
  exact Submodule.disjoint_def.mpr fun z hz h => ExpGrading.inj (hB (hx hz)) qbar.zero_mem
    (by rw [map_zero]; exact h)

theorem exp_ai_option [CMTheory] (hB : (B : Set ℂ) ⊆ qbar) (ht : t ∈ C)
    (hx : Submodule.span ℚ (range x) = B) (hi : LinearIndependent ℚ x) :
    (¬AlgebraicIndependent qbar (fun i => Option.elim i t (exp ∘ x))) ↔
      t ∈ (expField (common B)).acl := by
  rw [AlgebraicIndependent.option_iff, and_iff_right (exp_ai hB hx.le hi),
      ← transcendental_adjoin_iff, Transcendental, not_not, ← mem_acl,
      ← expField_span hx, mem_acl, mem_acl, descent hB ht]

omit [ExpGrading] in
theorem expField_one (β : ℂ) :
    (expField (Submodule.span ℚ {β})).acl = (adjoin qbar {exp β}).acl := by
  rw [expField_acl, expSpace, Submodule.map_span, ← mField_span, image_singleton,
    image_singleton, mclass_exp]

omit [ExpGrading] in
theorem li_pair_swap {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {x y : V} :
    LinearIndependent K ![x,y] ↔ LinearIndependent K ![y,x] :=
  linearIndependent_equiv' (Equiv.swap 0 1) (by ext i; fin_cases i <;> simp)

theorem expField_one_iff [Grading] (hβ : β ∈ qbar) (ht : t ∈ C) (hne : mclass t ≠ 0) :
    t ∈ (expField (Submodule.span ℚ {β})).acl ↔
      β ≠ 0 ∧ ¬LinearIndependent ℚ ![mclass t, mclass (exp β)] := by
  rw [expField_one, (Grading.free hβ).mem_acl_iff (by rintro _ rfl; exact exp_D _)
    (cm_le_D β ht.2), image_singleton, Submodule.mem_span_singleton]
  by_cases h : β = 0
  · simp [h, Ne.symm hne]
  rw [li_pair_swap, LinearIndependent.pair_iff' (exp_class_ne hβ h), and_iff_right h]
  simp only [ne_eq, not_forall, not_not]

theorem Conjugation.assemblyStep [Grading] [CMTheory] : Conjugation where
  descent _ h _ := EP.descent h
  criterion B hB hr t ht hne J b := by
    have hx : Submodule.span ℚ (range (B.subtype ∘ b)) = B := by
      rw [range_comp, ← Submodule.map_span, b.span_eq]
      simp
    have hi := b.linearIndependent.map' B.subtype (by simp)
    refine (exp_ai_option hB ht hx hi).trans ?_
    constructor
    · intro h
      obtain ⟨β,hβ⟩ := rank_le_one_iff.mp hr
      have he : common B = Submodule.span ℚ {β.val} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr β.prop))
        intro z hz
        obtain ⟨r,hr⟩ := hβ ⟨z,hz⟩
        exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val hr⟩
      rw [he, expField_one_iff (hB β.prop.1) ht hne] at h
      exact ⟨_, h.1, he, h.2⟩
    · rintro ⟨β,hn,he,h⟩
      have hβ : β ∈ common B := he ▸ Submodule.subset_span rfl
      rwa [he, expField_one_iff (hB hβ.1) ht hne, and_iff_right hn]

end

/-! ## The example indexed by primes -/

/-- Independence of square roots, via the associated Galois characters. -/
theorem li_sqrt {ι : Type*} {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (hs : ∀ i j, IsSquare (n i * n j) → i = j)
    {x : ι → ℂ} (hx : ∀ i, x i ^ 2 = n i) :
    LinearIndependent ℚ x := by
  have hne (i) : x i ≠ 0 := by
    suffices x i ^ 2 ≠ 0 by exact fun h => this (by simp [h])
    rw [hx]
    exact_mod_cast (hn i).ne'
  have pm (i) (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (x i) = x i ∨ σ (x i) = -(x i) := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hx, map_natCast]
  let χ (i) : (ℂ ≃ₐ[ℚ] ℂ) →* ℂ :=
    { toFun σ := σ (x i) / x i
      map_one' := div_self (hne i)
      map_mul' := by
        intro σ τ
        change σ (τ _) / _ = _
        rcases pm i τ with e | e <;> simp [e, neg_div, hne i] }
  have hχ : Function.Injective χ := by
    intro i j e
    have hm : x i * x j ∈ (⊥ : IntermediateField ℚ ℂ) := by
      refine (Fields.fixed_iff _ _).mp fun σ => ?_
      have h : σ (x i) / x i = σ (x j) / x j := DFunLike.congr_fun e σ
      rw [map_mul, (div_eq_iff (hne i)).mp h]
      rcases pm j σ with e | e <;> simp [e, hne j]
    obtain ⟨r,hr⟩ := hm
    apply hs i j
    refine Rat.isSquare_natCast_iff.mp ⟨r, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    change algebraMap _ _ r = _ at hr
    rw [map_natCast, map_mul, hr, Nat.cast_mul, ← sq, mul_pow, hx, hx]
  have h := ((linearIndependent_monoidHom _ ℂ).comp χ hχ).units_smul
    (fun i => Units.mk0 _ (hne i))
  let f := LinearMap.pi (fun σ : ℂ ≃ₐ[ℚ] ℂ => σ.toLinearMap)
  apply LinearIndependent.of_comp f
  refine LinearIndependent.restrict_scalars (smul_left_injective ℚ (one_ne_zero (α := ℂ))) ?_
  refine (congrArg (fun a => LinearIndependent ℂ a) ?_).mp h
  funext i σ
  exact mul_div_cancel₀ _ (hne i)

namespace PrimeExample

open Nat (Primes)

def n (i : Option Primes) : ℕ := i.elim 1 Subtype.val

def x (i : Option Primes) : ℝ := i.elim 1 (fun p => √p.val)

def y (i : Option Primes) : ℂ := i.elim 1 (fun p => (1 + I) * √p.val)

theorem n_pos (i) : 0 < n i := by
  cases i with
  | none => exact Nat.one_pos
  | some p => exact p.prop.pos

theorem n_square (i j) (h : IsSquare (n i * n j)) : i = j := by
  have hd (p : Primes) (m : ℕ) (h : IsSquare (p.val * m)) : p.val ∣ m := by
    obtain ⟨r,e⟩ := h
    have h' : p.val ∣ r := by
      apply p.prop.dvd_of_dvd_pow (n := 2)
      rw [sq, ← e]
      exact dvd_mul_right _ _
    obtain ⟨k,rfl⟩ := h'
    refine ⟨k*k, mul_left_cancel₀ p.prop.pos.ne' ?_⟩
    rw [e]; ring
  rcases i with _|p <;> rcases j with _|q
  · rfl
  · rw [mul_comm] at h
    exact absurd (hd q 1 h) q.prop.not_dvd_one
  · exact absurd (hd p 1 h) p.prop.not_dvd_one
  · exact congrArg some (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
      (hd p q.val h)))

set_option backward.isDefEq.respectTransparency false in
theorem x_sq (i) : x i ^ 2 = n i := by
  cases i <;> simp [x, n]

def B : Submodule ℚ ℂ := Submodule.span ℚ (range y)

theorem li : LinearIndependent ℚ ((reLm.restrictScalars ℚ) ∘ y) := by
  have e : _ = x := show (reLm.restrictScalars ℚ) ∘ y = _ by
    funext i
    change (y i).re = _
    cases i <;> simp [x, y]
  rw [e]
  apply LinearIndependent.of_comp (ofRealCLM.toLinearMap.restrictScalars ℚ)
  apply li_sqrt n_pos n_square
  intro i
  change (x i : ℂ) ^ 2 = _
  exact_mod_cast x_sq i

theorem inter : common B = Submodule.span ℚ {1} := by
  let f := (ofRealCLM.toLinearMap.comp (reLm - imLm)).restrictScalars ℚ
  have hf : B ≤ (Submodule.span ℚ {1}).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (↑((y i).re - (y i).im) : ℂ) ∈ Submodule.span ℚ {1}
    cases i <;> simp [y]
  have h1 : (1 : ℂ) ∈ B := Submodule.subset_span ⟨none,rfl⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
    ⟨h1, show conj 1 ∈ B by simpa⟩))
  rintro z ⟨hz,hc⟩
  have hi : InjOn (reLm.restrictScalars ℚ) B :=
    LinearMap.injOn_of_disjoint_ker le_rfl (Submodule.range_ker_disjoint li)
  have him := conj_eq_iff_im.mp (hi (show conj z ∈ B from hc) hz (conj_re z))
  have : f z = z := by
    change (↑(z.re - z.im) : ℂ) = z
    apply Complex.ext <;> simp [him]
  exact this ▸ (show f z ∈ _ from hf hz)

theorem alg : (B : Set ℂ) ⊆ qbar := by
  change B ≤ qbar.toSubalgebra.toSubmodule
  apply Submodule.span_le.mpr
  rintro _ ⟨(_|p),rfl⟩
  · exact qbar.one_mem
  exact qbar.mul_mem (qbar.add_mem qbar.one_mem I_alg) (by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]
    exact mem_algebraicClosure_iff.mp (qbar.natCast_mem _))

theorem ai [CMTheory] [ExpGrading] {t : ℂ} (ht : t ∈ C)
    (he : AlgebraicIndependent qbar ![exp 1, t]) :
    AlgebraicIndependent qbar (primesFamily t) := by
  have hi : AlgebraicIndependent qbar (fun i => Option.elim i t (exp ∘ y)) := by
    apply not_not.mp
    rw [exp_ai_option alg ht rfl (li.of_comp _), inter, expField_one, mem_acl]
    apply transcendental_adjoin_iff.mpr
    have h := he.transcendental_adjoin (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by decide)
    rwa [image_singleton] at h
  let f : Fin 2 ⊕ Primes → Option (Option Primes) := Sum.elim ![some none, none] (some ∘ some)
  have hf : Function.Injective f := by
    refine Sum.elim_injective.mpr ⟨?_, fun _ _ e => Option.some.inj (Option.some.inj e), ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i p
      fin_cases i <;> simp
  rw [show primesFamily t = (fun i => Option.elim i t (exp ∘ y)) ∘ f by
    funext i; rcases i with i|p; fin_cases i <;> rfl; rfl]
  exact hi.comp _ hf

end PrimeExample

theorem tate_class : mclass tatePeriod = mclass π := by
  rw [show tatePeriod = (2 * I) * π by unfold tatePeriod; ring]
  exact mclass_mul_left (mul_ne_zero (by norm_num) I_ne_zero)
    (qbar.mul_mem (by norm_num) I_alg) _

theorem pi_mem : (π : ℂ) ∈ C :=
  ⟨by exact_mod_cast Real.pi_ne_zero, tate_class ▸ tate_mem_cmSpace⟩

theorem EllipticPeriod.mem {t : ℂ} (h : EllipticPeriod t) : t ∈ C := by
  obtain ⟨E, _, _, _, D, x, _, hp⟩ := h
  exact ⟨hp.ne, hp.mem_cmSpace⟩

theorem PrimesExample.assemblyStep [CMTheory] [ExpGrading] (hp : ExpAndPi) (he : ExpElliptic) :
    PrimesExample := by
  rintro t (rfl|ht)
  · exact PrimeExample.ai pi_mem (hp 1 qbar.one_mem one_ne_zero)
  · exact PrimeExample.ai ht.mem (he 1 qbar.one_mem one_ne_zero _ ht)

end OAI.NumberTheory.Transcendence.Exponential.EP
