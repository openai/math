module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real multiplicities in a quaternionic representation

For P6 `ze:real`. We use the type by real endomorphism-dimension (1, 2, 4).
As usual, multiplicity of an irreducible is Hom-dimension / endomorphism-dimension.

* `real_table`: split real intertwiners into linear and antilinear parts. If the
  target has a quaternionic structure (or just an antilinear automorphism), this
  doubles the dimension; if considering endomorphisms of an irreducible with no
  such map then no change. An irreducible complex source restricts to either
  one or two copies of any real summand. Applying to both Hom and End gives the
  table by dimensions alone.
* `real_basis`: evaluation at any unit vector induces the same scalar product on
  the real Hom space by a simple maximum principle.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes

open Representation Function Complex Module

section multiplicity
variable {G V D W : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [AddCommGroup D] [Module ℝ D]
  (ρ : Representation ℂ G V) (τ : Representation ℝ G D) (σ : Representation ℂ G W)

noncomputable section

@[expose] public section
def realRep : Representation ℝ G V where
  toFun g := (ρ g).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def HasAnti := ∃ j : (realRep σ).Equiv (realRep σ), ∀ x, j (I • x) = -(I • j x)

def RealTable (m d n : ℕ) : Prop :=
  d = 1 ∧ n = 2 * m ∨ (d = 2 ∨ d = 4) ∧ n = 4 * m

end

local infixr:50 " ⟶ " => IntertwiningMap

lemma coe_smul' (x : ℝ) (v : V) : (x : ℂ) • v = x • v :=
  IsScalarTower.algebraMap_smul ℂ x v

variable {ρ σ τ}

def inclusion : (ρ ⟶ σ) →ₗ[ℝ] (realRep ρ ⟶ realRep σ) where
  toFun f := ⟨f.toLinearMap.restrictScalars ℝ, fun g => LinearMap.ext <| f.isIntertwining _ _ g⟩
  map_add' _ _ := rfl
  map_smul' r f := by
    ext x
    exact coe_smul' r (f x)

lemma inclusion_injective :
    Injective (inclusion (ρ := ρ) (σ := σ)) :=
  fun _ _ h => DFunLike.ext _ _ fun x => DFunLike.congr_fun h x

lemma mem_range (f : realRep ρ ⟶ realRep σ) :
    f ∈ LinearMap.range inclusion ↔ ∀ x, f (I • x) = I • f x := by
  constructor
  · rintro ⟨g, rfl⟩ x; exact map_smul g I x
  · intro h
    let f' : V →ₗ[ℂ] W := { f.toLinearMap with
      map_smul' := fun c v => by
        change f (c • v) = c • f v
        rw [← re_add_im c]
        simp only [add_smul, mul_smul, coe_smul', map_add, map_smul, h] }
    exact ⟨⟨f', fun g => LinearMap.ext <| f.isIntertwining _ _ g⟩, rfl⟩

def iMap : realRep ρ ⟶ realRep ρ :=
  ⟨(I • LinearMap.id (R := ℂ) (M := V)).restrictScalars ℝ,
    fun g => LinearMap.ext fun x => (map_smul (ρ g) I x).symm⟩

omit [IsScalarTower ℝ ℂ V] [Module ℝ V] in
lemma twice_i (x : V) : I • I • x = -x := by rw [smul_smul, I_mul_I, neg_one_smul]

lemma split (f : realRep ρ ⟶ realRep σ) :
    ∃ (p : ρ ⟶ σ) (q : realRep ρ ⟶ realRep σ),
      (∀ x, q (I • x) = -(I • q x)) ∧ inclusion p + q = f := by
  let h := (2 : ℝ)⁻¹ • f
  let k := iMap.comp (h.comp iMap)
  obtain ⟨p, hp⟩ := (mem_range (h - k)).mpr fun x => by
    change h _ - I • h (I • I • x) = I • (h x - I • h (I • x))
    rw [smul_sub, twice_i, twice_i, map_neg, smul_neg]; abel
  refine ⟨p, h + k, fun x => ?_, ?_⟩
  · change h _ + I • h (I • I • x) = -(I • (h x + I • h (I • x)))
    rw [smul_add, twice_i, twice_i, map_neg, smul_neg]; abel
  · rw [hp, show h - k + (h + k) = h + h by abel, ← two_smul ℝ]
    exact smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0) f

lemma twice (ha : HasAnti σ) :
    Nonempty (((ρ ⟶ σ) × (ρ ⟶ σ)) ≃ₗ[ℝ] (realRep ρ ⟶ realRep σ)) := by
  obtain ⟨j, hj⟩ := ha
  let f := inclusion.coprod
    ((IntertwiningMap.llcomp _ _ _ j.toIntertwiningMap).comp (inclusion (ρ := ρ)))
  refine ⟨.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨p, q⟩ h
    have hp x : p x + j (q x) = 0 := DFunLike.congr_fun h x
    have hp0 x : p x = 0 := by
      have hp' := hp (I • x)
      rw [map_smul, map_smul, hj, ← smul_neg, ← smul_add,
        smul_eq_zero_iff_right I_ne_zero] at hp'
      rw [← sub_eq_add_neg, sub_eq_zero] at hp'
      have := hp x
      rw [← hp', ← two_smul ℂ] at this
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp this
    refine Prod.ext (DFunLike.ext _ _ hp0) (DFunLike.ext _ _ fun x => ?_)
    change q x = 0
    simpa [hp0] using hp x
  · intro g
    obtain ⟨p, q, hq, rfl⟩ := split g
    obtain ⟨r, hr⟩ := (mem_range (j.symm.toIntertwiningMap.comp q)).mpr fun x => by
      apply j.injective
      simp [hj, hq]
    refine ⟨(p, r), ?_⟩
    change inclusion p + j.toIntertwiningMap.comp (inclusion r) = _
    rw [hr]
    congr 1
    exact DFunLike.ext _ _ fun x => j.apply_symm_apply _

variable [ρ.IsIrreducible]

lemma stable (S : Subrepresentation (realRep ρ)) (h : ∀ x ∈ S, I • x ∈ S) :
    (∀ x ∈ S, x = 0) ∨ (∀ x : V, x ∈ S) := by
  let T : Subrepresentation ρ :=
    ⟨{ S.toSubmodule with
        smul_mem' := by
          intro c x hx
          rw [← re_add_im c, add_smul, mul_smul, coe_smul', coe_smul']
          exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ hx)
            (S.toSubmodule.smul_mem _ (h _ hx)) },
      S.apply_mem_toSubmodule⟩
  change (∀ x ∈ T, x = 0) ∨ ∀ x, x ∈ T
  rcases eq_bot_or_eq_top T with h | h <;> rw [h]
  · exact .inl fun _ => id
  · exact .inr fun _ => trivial

lemma only [FiniteDimensional ℂ V] (ha : ¬ HasAnti ρ) :
    Nonempty ((ρ ⟶ ρ) ≃ₗ[ℝ] (realRep ρ ⟶ realRep ρ)) := by
  refine ⟨.ofBijective inclusion ⟨inclusion_injective, fun f => ?_⟩⟩
  obtain ⟨p, q, hq, rfl⟩ := split f
  have hstable : ∀ x ∈ q.range _ _, I • x ∈ q.range _ _ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-(I • x), by simp only [IntertwiningMap.toLinearMap_apply]; rw [map_neg, hq, neg_neg]⟩
  rcases stable _ hstable with h | h
  · have : q = 0 := DFunLike.ext _ _ fun x => h _ ⟨x, rfl⟩
    exact ⟨p, by rw [this, add_zero]⟩
  · have := FiniteDimensional.trans ℝ ℂ V
    exact (ha ⟨q.ofBijective
      ⟨q.toLinearMap.injective_iff_surjective.mpr h, h⟩, hq⟩).elim

open IntertwiningMap in
lemma dichotomy [Nontrivial D] (f : τ ⟶ realRep ρ) (hf : Injective f) :
    Nonempty (τ.Equiv (realRep ρ)) ∨ Nonempty ((τ.prod τ).Equiv (realRep ρ)) := by
  by_cases hs : Surjective f
  · exact .inl ⟨f.ofBijective ⟨hf, hs⟩⟩
  let g := f.comp (fst ℝ τ τ) + (iMap.comp f).comp (snd ℝ τ τ)
  refine .inr ⟨g.ofBijective ⟨?_, ?_⟩⟩
  · let S := f.range _ _ ⊓ (iMap.comp f).range _ _
    have h : ∀ x ∈ S, I • x ∈ S := by
      rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨⟨-v, by rw [map_neg, ← hv]; exact (twice_i _).symm⟩, ⟨u, by rw [← hu]; rfl⟩⟩
    have h0 := (stable S h).resolve_right fun h => hs fun x => (h x).1
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ he
    change f x + I • f y = 0 at he
    have hi : I • f y = 0 :=
      h0 _ ⟨⟨-x, by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right he)⟩, ⟨y, rfl⟩⟩
    rw [hi, add_zero] at he
    exact Prod.ext ((hf.eq_iff' (map_zero f)).mp he)
      ((hf.eq_iff' (map_zero f)).mp ((smul_eq_zero_iff_right I_ne_zero).mp hi))
  · have h : ∀ x ∈ g.range _ _, I • x ∈ g.range _ _ := by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      refine ⟨(-y, x), ?_⟩
      change f (-y) + I • f x = I • (f x + I • f y)
      rw [map_neg, smul_add, twice_i, add_comm]
    refine (stable _ h).resolve_left fun h0 => ?_
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    apply hx
    apply hf
    rw [map_zero]
    refine h0 _ ⟨(x, 0), ?_⟩
    change f x + I • f 0 = _
    rw [map_zero, smul_zero, add_zero]

section
variable {E F H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup H] [Module ℝ H]
  {σ₀ : Representation ℝ G E} {τ' : Representation ℝ G F} {σ₀' : Representation ℝ G H}

def bothCongr (e : τ.Equiv τ') (d : σ₀.Equiv σ₀') :
    (τ ⟶ σ₀) ≃ₗ[ℝ] (τ' ⟶ σ₀') where
  toFun f := d.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap)
  invFun f := d.symm.toIntertwiningMap.comp (f.comp e.toIntertwiningMap)
  left_inv f := DFunLike.ext _ _ fun x => by
    change d.symm (d (f (e.symm (e x)))) = _; simp
  right_inv f := DFunLike.ext _ _ fun x => by
    change d (d.symm (f (e (e.symm x)))) = _; simp
  map_add' _ _ := DFunLike.ext _ _ fun x => map_add d _ _
  map_smul' _ _ := DFunLike.ext _ _ fun x => map_smul d _ _

open IntertwiningMap in
def prodRight : (σ₀ ⟶ τ.prod τ) ≃ₗ[ℝ] (σ₀ ⟶ τ) × (σ₀ ⟶ τ) where
  toFun f := ((fst _ _ _).comp f, (snd _ _ _).comp f)
  invFun f := prod f.1 f.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open IntertwiningMap in
def prodLeft : (τ.prod τ ⟶ σ₀) ≃ₗ[ℝ] (τ ⟶ σ₀) × (τ ⟶ σ₀) where
  toFun f := (f.comp (inl _ _ _), f.comp (inr _ _ _))
  invFun f := f.1.comp (fst _ _ _) + f.2.comp (snd _ _ _)
  left_inv f := DFunLike.ext _ _ fun x => by
    change f (x.1, 0) + f (0, x.2) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv f := Prod.ext
    (DFunLike.ext _ _ fun x => by
      change f.1 x + f.2 0 = _
      rw [map_zero, add_zero])
    (DFunLike.ext _ _ fun x => by
      change f.1 0 + f.2 x = _
      rw [map_zero, zero_add])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

/-- Real multiplicity table for an irreducible real module injecting into the complex
irreducible ρ. (Doesn't need irreducibility on the real side in this form.) -/
public theorem real_table [FiniteDimensional ℂ V] [FiniteDimensional ℂ (IntertwiningMap ρ σ)]
    [Nontrivial D] (ha : HasAnti σ)
    (f : IntertwiningMap τ (realRep ρ)) (hf : Injective f) :
    FiniteDimensional ℝ (IntertwiningMap τ (realRep σ)) ∧
    RealTable (finrank ℂ (IntertwiningMap ρ σ)) (finrank ℝ (IntertwiningMap τ τ))
      (finrank ℝ (IntertwiningMap τ (realRep σ))) := by
  have := FiniteDimensional.trans ℝ ℂ (ρ ⟶ σ)
  obtain ⟨e⟩ := twice (ρ := ρ) ha
  have := e.finiteDimensional
  have hm : finrank ℝ (realRep ρ ⟶ realRep σ) = 4 * finrank ℂ (ρ ⟶ σ) := by
    rw [← e.finrank_eq, finrank_prod, ← finrank_mul_finrank _ ℂ, finrank_real_complex]
    omega
  have ht : finrank ℝ (realRep ρ ⟶ realRep ρ) = 2 ∨
      finrank ℝ (realRep ρ ⟶ realRep ρ) = 4 := by
    by_cases h : HasAnti ρ
    · obtain ⟨e'⟩ := twice (ρ := ρ) h
      have := FiniteDimensional.trans ℝ ℂ (ρ ⟶ ρ)
      right
      rw [← e'.finrank_eq, finrank_prod, ← finrank_mul_finrank _ ℂ, finrank_real_complex,
          IsIrreducible.finrank_intertwiningMap_self]
    · obtain ⟨e'⟩ := only h
      left
      rw [← e'.finrank_eq, ← finrank_mul_finrank _ ℂ, finrank_real_complex,
          IsIrreducible.finrank_intertwiningMap_self]
  rcases dichotomy f hf with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · let r := bothCongr d (.refl (realRep σ))
    rw [← r.finrank_eq] at hm
    rw [← (bothCongr d d).finrank_eq] at ht
    exact ⟨r.symm.finiteDimensional, Or.inr ⟨ht, hm⟩⟩
  · have := FiniteDimensional.trans ℝ ℂ V
    have : FiniteDimensional ℝ D := .of_injective f.toLinearMap hf
    let r := ((bothCongr d (.refl (realRep σ))).symm.trans prodLeft)
    have := r.finiteDimensional
    have : FiniteDimensional ℝ (τ ⟶ realRep σ) :=
      .of_surjective (LinearMap.fst ℝ _ (τ ⟶ realRep σ)) LinearMap.fst_surjective
    rw [r.finrank_eq, finrank_prod] at hm
    rw [← (bothCongr d d).finrank_eq, prodLeft.finrank_eq, finrank_prod,
      prodRight.finrank_eq, finrank_prod] at ht
    exact ⟨inferInstance, Or.inl (by omega)⟩

end

end multiplicity

section basis

open Metric

variable {G D W : Type*} [Group G] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {τ : Representation ℝ G D} {σ : Representation ℝ G W}
  [FiniteDimensional ℝ D] [τ.IsIrreducible]
  (hτ : ∀ g x, ‖τ g x‖ = ‖x‖)
  (hσ : ∀ g x, ‖σ g x‖ = ‖x‖)

include hτ hσ

lemma eval_eq (f : IntertwiningMap τ σ) {x y : D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖f x‖ = ‖f y‖ := by
  have hcont : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : D) 1).exists_isMaxOn
    ⟨x, by simpa⟩ (hcont.norm.continuousOn)
  have hz1 : ‖z‖ = 1 := by simpa using hz
  let c := ‖f z‖ ^ 2
  have h (w) : ‖f w‖ ^ 2 ≤ c * ‖w‖ ^ 2 := by
    by_cases hw : w = 0
    · simp [hw]
    have hp := norm_pos_iff.mpr hw
    have h' : ‖f (‖w‖⁻¹ • w)‖ ≤ ‖f z‖ := hmax (by simp [norm_smul, hp.ne'])
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp, mul_comm] at h'
    unfold c
    rw [← mul_pow]
    gcongr
  let S : Subrepresentation τ :=
    ⟨{ carrier := {w | ‖f w‖ ^ 2 = c * ‖w‖ ^ 2}
       zero_mem' := by simp
       smul_mem' := by
         rintro a w (hw : ‖f _‖ ^ 2 = _)
         simp only [Set.mem_ofPred_eq, map_smul, norm_smul, mul_pow, hw]
         ring
       add_mem' := by
         rintro u v (hu : ‖f _‖ ^ 2 = _) (hv : ‖f _‖ ^ 2 = _)
         refine (h _).antisymm ?_
         have hpar := parallelogram_law_with_norm ℝ (f u) (f v)
         rw [← map_add, ← map_sub, hu, hv] at hpar
         linarith only [hpar, h (u - v),
           congrArg (c * ·) (parallelogram_law_with_norm ℝ u v)] },
     by
       intro g w hw
       change ‖f (τ g w)‖ ^ 2 = c * ‖τ g w‖ ^ 2
       rw [f.isIntertwining, hτ, hσ]
       exact hw⟩
  have htop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun he => by
    have hz' : z ∈ S := by
      change ‖f z‖ ^ 2 = c * ‖z‖ ^ 2
      rw [hz1, one_pow, mul_one]
    rw [he] at hz'
    simp [show z = 0 from hz'] at hz1
  have he w : ‖f w‖ ^ 2 = c * ‖w‖ ^ 2 :=
    show w ∈ S from htop.symm ▸ (by trivial)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), he, he, hx, hy]

lemma eval_inner (f g : IntertwiningMap τ σ) {x y : D} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ (f x) (g x) = inner ℝ (f y) (g y) := by
  have h : ‖f x + g x‖ = ‖f y + g y‖ := eval_eq hτ hσ (f + g) hx hy
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    h, eval_eq hτ hσ f hx hy, eval_eq hτ hσ g hx hy]

/-- Basis assertion for real multiplicity spaces. -/
public theorem real_basis [Nontrivial D] [FiniteDimensional ℝ (IntertwiningMap τ σ)] :
    ∃ b : Basis (Fin (finrank ℝ (IntertwiningMap τ σ))) ℝ (IntertwiningMap τ σ),
      ∀ x : D, ‖x‖ = 1 → Orthonormal ℝ (fun i => b i x) := by
  obtain ⟨y, hy⟩ : (sphere (0 : D) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hy1 : ‖y‖ = 1 := by simpa using hy
  let ev : IntertwiningMap τ σ →ₗ[ℝ] W :=
    ⟨⟨fun f => f y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let e := LinearEquiv.ofInjective ev (by
    rw [injective_iff_map_eq_zero]
    intro f h
    exact (IsIrreducible.injective_or_eq_zero f).resolve_left fun hf =>
      by simp [hf (h.trans (map_zero f).symm)] at hy1)
  let b := stdOrthonormalBasis ℝ (LinearMap.range ev)
  rw [e.finrank_eq]
  refine ⟨b.toBasis.map e.symm, fun x hx => orthonormal_iff_ite.mpr fun i j => ?_⟩
  rw [Basis.map_apply, Basis.map_apply, eval_inner hτ hσ _ _ hx hy1]
  change inner ℝ (e (e.symm (b i))) (e (e.symm (b j))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact orthonormal_iff_ite.mp b.orthonormal i j

end basis

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes
