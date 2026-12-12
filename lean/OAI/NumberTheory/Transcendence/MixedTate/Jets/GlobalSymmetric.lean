module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalRegular
import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Symmetric products on projective coordinates

Over the complex numbers. Detect separation and nonzero tangents
by pure powers of linear forms.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets
open AlgebraicGeometry Analytic Exponential.Siegel
open CategoryTheory Function Filter Topology
open scoped Matrix.Norms.Elementwise

local notation "k" => (qbar : Type)
local notation "IF" => IntermediateField k ℂ
namespace Global

namespace Symmetric

open PSpace

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

local notation "V" => ι → ℂ
local notation "W" => (J → ι) → ℂ

def tensor (v : J → V) : W :=
  fun t => ∑ σ : Equiv.Perm J, ∏ j, v (σ j) (t j)

omit [Fintype ι] [DecidableEq ι] in
lemma tensor_perm (v : J → V) (τ : Equiv.Perm J) :
    tensor (v ∘ τ) = tensor v :=
  funext fun _ => Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

omit [Fintype ι] [DecidableEq ι] in
lemma tensor_smul (c : J → ℂ) (v : J → V) :
    tensor (fun j => c j • v j) = (∏ j, c j) • tensor v := by
  funext t
  simp only [tensor, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Equiv.prod_comp, Finset.mul_sum]

def testRaw (L : (V) →L[ℂ] ℂ) : (W) →ₗ[ℂ] ℂ where
  toFun w := ∑ t, w t * ∏ j, L (Pi.single (t j) 1)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

def test (L : (V) →L[ℂ] ℂ) : (W) →L[ℂ] ℂ :=
  ((Fintype.card (Equiv.Perm J) : ℂ)⁻¹ • testRaw L).toContinuousLinearMap

lemma test_eq (L : (V) →L[ℂ] ℂ) (v : J → V) :
    test L (tensor v) = ∏ j, L (v j) := by
  have h (x : V) : ∑ i, x i * L (Pi.single i 1) = L x := by
    conv_rhs => rw [← show (∑ i, x i • (Pi.single i 1 : V)) = x from by
      funext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul]
  change (Fintype.card (Equiv.Perm J) : ℂ)⁻¹ *
    (∑ t, tensor v t * ∏ j, L (Pi.single (t j) 1)) = _
  simp only [tensor, Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have hv (σ : Equiv.Perm J) :
      (∑ t : J → ι, ∏ j, v (σ j) (t j) * L (Pi.single (t j) 1)) = ∏ j, L (v j) := by
    rw [← Fintype.prod_sum (fun j i => v (σ j) i * L (Pi.single i 1))]
    simp only [h]
    exact Equiv.prod_comp σ (fun j => L (v j))
  simp only [hv]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

omit [DecidableEq ι] in
lemma avoid {A : Type} [Finite A] (S : Submodule ℂ (V)) (v : A → V)
    (h : ∀ i, v i ∉ S) :
    ∃ L : (V) →L[ℂ] ℂ, (∀ x ∈ S, L x = 0) ∧ ∀ i, L (v i) ≠ 0 := by
  obtain ⟨F,hF⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun i => S.mkQ (v i)) (fun i => by simpa using h i)
  refine ⟨(F.comp S.mkQ).toContinuousLinearMap, fun x hx => ?_, hF⟩
  change F (S.mkQ x) = _
  rw [show S.mkQ x = 0 from by simpa using hx, map_zero]

lemma tensor_ne {v : J → V} (h : ∀ j, v j ≠ 0) : tensor v ≠ 0 := by
  obtain ⟨L,_,hl⟩ := avoid ⊥ v h
  intro e
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hl j) (by rw [← test_eq, e, map_zero])

-- Projective symmetric product.
def symm (x : J → CP ι) : CP (J → ι) :=
  ofVec (tensor (fun j => (exists_rep (x j)).choose))
    (CP.unimod_iff_ne_zero.mpr (tensor_ne fun j => CP.rep_ne_zero (exists_rep (x j)).choose_spec))

lemma rep_symm {x : J → CP ι} {v : J → V} (h : ∀ j, Rep (x j) (v j)) :
    Rep (symm x) (tensor v) := by
  choose c hc using fun j => (exists_rep (x j)).choose_spec.exists_unit_smul (h j)
  let u j := (exists_rep (x j)).choose
  rw [show v = fun j => (c j : ℂ) • u j from funext fun j => (hc j).symm, tensor_smul]
  exact CP.rep_smul (rep_ofVec ..) (Finset.prod_ne_zero_iff.mpr fun j _ => (c j).ne_zero)

lemma perm (x : J → CP ι) (τ : Equiv.Perm J) : symm (x ∘ τ) = symm x := by
  choose v hv using fun j => exists_rep (x j)
  exact (rep_symm (x := x ∘ τ) (v := v ∘ τ) (fun j => hv _)).unique (by
    rw [tensor_perm]; exact rep_symm hv)

omit [Fintype ι] [DecidableEq ι] in
lemma not_span {a b : CP ι} {u v : V}
    (ha : Rep a u) (hb : Rep b v) (hne : b ≠ a) : v ∉ Submodule.span ℂ {u} := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨c,rfl⟩
  have : c ≠ 0 := fun e => CP.rep_ne_zero hb (by rw [e,zero_smul])
  exact hne (hb.unique (CP.rep_smul ha this))

lemma separates {x y : J → CP ι} (h : symm x = symm y) (i) :
    x i ∈ Set.range y := by
  choose u hu using fun j => exists_rep (x j)
  choose v hv using fun j => exists_rep (y j)
  by_contra n
  obtain ⟨L,hL,l⟩ := avoid (Submodule.span ℂ {u i}) v (fun j =>
    not_span (hu i) (hv j) (fun e => n ⟨j,e⟩))
  obtain ⟨c,hc⟩ := (rep_symm hu).exists_unit_smul (h.symm ▸ rep_symm hv)
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => l j) (by
    rw [← test_eq, ← hc, Units.smul_def, map_smul, test_eq,
      Finset.prod_eq_zero (Finset.mem_univ i) (hL _ (Submodule.mem_span_singleton_self _)), smul_zero])

variable {M : Type} [TopologicalSpace M] [Plots M] {p : M}

omit [DecidableEq ι] in
lemma hol_tensor {v : M → J → V} (h : ∀ j, HolAt (fun t => v t j) p) :
    HolAt (tensor ∘ v) p := by
  unfold tensor Function.comp
  fun_prop

lemma hol {x : M → J → CP ι} (h : ∀ j, HolAt (fun t => x t j) p) :
    HolAt (symm ∘ x) p := by
  choose v hv r using fun j => CP.regAt_iff_exists_rep.mp (h j)
  refine CP.regAt_iff_exists_rep.mpr ⟨_, hol_tensor (v := fun t j => v j t) hv, ?_⟩
  filter_upwards [eventually_all.mpr r] with t ht
  exact rep_symm ht

lemma continuous : Continuous (symm : (J → CP ι) → _) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (hol (x := id) (regAt_pi.mp regAt_id)).continuousAt

omit [DecidableEq ι] in
lemma eval_zero {x : M → CP ι} {v : M → V} (hv : HolAt v p)
    (r : ∀ᶠ t in 𝓝 p, Rep (x t) (v t))
    {d : Tg p} (hd : dHol x p d = 0) (L : (V) →L[ℂ] ℂ)
    (he : L (v p) = 0) : d.eval (L ∘ v) = 0 := by
  have hx : HolAt x p := CP.regAt_iff_exists_rep.mpr ⟨_,hv,r⟩
  obtain ⟨i,hi⟩ := exists_inChart (x p)
  let g := L ∘ normVec i
  have hg : HolAt g (x p) := (holAt_of_analyticAt (L.analyticAt _)).comp (CP.regAt_normVec hi)
  have q : (fun t => v t i * g (x t)) =ᶠ[𝓝 p] L ∘ v := by
    filter_upwards [r,hx.continuousAt.eventually (CP.eventually_inChart hi)] with t hr ht
    exact (L.map_smul ..).symm.trans (congrArg L (hr.smul_normVec ht))
  have e : (g ∘ x) p = 0 := (mul_eq_zero.mp (q.eq_of_nhds.trans he)).resolve_left
    (r.self_of_nhds.inChart_iff.mp hi).ne_zero
  refine (d.eval_congr q.symm).trans ((d.eval_mul (regAt_pi.mp hv i) (hg.comp hx)).trans ?_)
  rw [e, ← dHol_eval hx d hg, hd]
  simp

omit [DecidableEq ι] in
lemma transverse {x : M → CP ι} (h : HolImmersionAt x p)
    {i} (hi : InChart (x p) i) {d : Tg p} (hd : d ≠ 0) :
    derHol (normVec i ∘ x) p d ∉ Submodule.span ℂ {normVec i (x p)} := by
  have : Nonempty ι := ⟨i⟩
  have n := h.holAt.continuousAt.eventually (CP.eventually_inChart hi)
  have imm : HolImmersionAt (normVec i ∘ x) p := .of_comp
    (CP.regAt_proj (CP.rep_ne_zero hi.rep)) ((CP.regAt_normVec hi).comp h.holAt)
    (h.congr (n.mono fun _ hw => (CP.proj_of_rep hw.rep).symm))
  rw [Submodule.mem_span_singleton]
  rintro ⟨c,hc⟩
  have := congrFun hc i
  rw [derHol_apply imm.holAt, derHol_congr
    (show (fun t => (normVec i ∘ x) t i) =ᶠ[𝓝 p] fun _ => 1 from n.mono fun _ hw => hw.normVec_self),
    derHol_const, LinearMap.zero_apply, Pi.smul_apply, hi.normVec_self, smul_eq_mul, mul_one] at this
  rw [this, zero_smul] at hc
  exact hd (((injective_derHol_iff ..).mpr imm.injective_dHol) (by rw [map_zero, hc]))

lemma immersion [CManifold M] {x : M → J → CP ι}
    (h : ∀ j, HolAt (fun t => x t j) p) (inj : Function.Injective (x p))
    {j} (imm : HolImmersionAt (fun t => x t j) p) :
    HolImmersionAt (symm ∘ x) p := by
  choose i hi using fun a => exists_inChart (x p a)
  let v := fun t a => normVec (i a) (x t a)
  have hv (a) : HolAt (fun t => v t a) p := (CP.regAt_normVec (hi a)).comp (f := fun t => x t a) (h a)
  have r : ∀ᶠ t in 𝓝 p, Rep ((symm ∘ x) t) ((tensor ∘ v) t) := by
    filter_upwards [eventually_all.mpr (fun a =>
      (h a).continuousAt.eventually (CP.eventually_inChart (hi a)))] with t ht
    exact rep_symm fun a => (ht a).rep
  refine HolImmersionAt.of_injective_dHol (hol h) ((injective_iff_map_eq_zero _).mpr (fun d hd => ?_))
  by_contra n
  let U := {a // a ≠ j}
  obtain ⟨L,hL,hl⟩ := avoid (Submodule.span ℂ {v p j})
    (fun a : Option U => a.elim (derHol (fun t => v t j) p d) (fun b => v p b.val)) (by
      rintro (_|⟨a,n⟩)
      · exact transverse imm (hi j) n
      · exact not_span (hi j).rep (hi a).rep (fun e => n (inj e)))
  let f := fun a t => L (v t a)
  let g := fun t => ∏ a ∈ Finset.univ.erase j, f a t
  have eq : test L ∘ (tensor ∘ v) = fun t => f j t * g t := funext fun t =>
    (test_eq L (v t)).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  have e : f j p = 0 := hL _ (Submodule.mem_span_singleton_self _)
  have zero := eval_zero (hol_tensor hv) r hd (test L)
    ((congrFun eq p).trans (show f j p * g p = 0 by rw [e,zero_mul]))
  have hf a : HolAt (f a) p := (holAt_of_analyticAt (L.analyticAt _)).comp (f := fun t => v t a) (hv a)
  have hg : HolAt g p := RegAt.prod (fun a _ => hf a)
  have ng : g p ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun a ha => hl (some ⟨a,(Finset.mem_erase.mp ha).1⟩))
  rw [eq, d.eval_mul (hf j) hg, e, zero_mul, zero_add] at zero
  exact hl none ((clm_derHol (hv j) L d).trans ((mul_eq_zero.mp zero).resolve_left ng))

lemma vf_le {x : J → CP ι} {L : IF} [IsAlgClosed L]
    (h : ∀ j, vf (cp.symm (x j)) ≤ L) :
    vf (cp.symm (symm x)) ≤ L := by
  choose v hv m using fun j => cp_vf_rep (cp.symm (x j))
  simp only [Homeomorph.apply_symm_apply] at hv
  refine cp_vf_le (v := tensor v) (by rw [Homeomorph.apply_symm_apply]; exact rep_symm hv) ?_
  exact fun _ => sum_mem fun _ _ => prod_mem fun _ _ => h _ (m ..)

lemma proper {A : Type} [TopologicalSpace A] (x : A → J → CP ι) (hx : Continuous x)
    (j : J) (he : IsInducing (fun a => x a j)) (hr : ∀ a i, ∃ b, x b j = x a i) :
    IsProperMap (Set.rangeFactorization (cp.symm ∘ symm ∘ x)) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨(cp.symm.continuous.comp (continuous.comp hx)).subtype_mk _, ?_⟩
  rintro F ⟨_,a,rfl⟩ h
  have h₁ : Tendsto (cp.symm ∘ symm ∘ x) (F : Filter A) (𝓝 (cp.symm (symm (x a)))) :=
    tendsto_subtype_rng.mp h
  let u := (F.map x).lim
  have w : Tendsto x F (𝓝 u) := (F.map x).le_nhds_lim
  have eq : symm u = symm (x a) := cp.symm.injective
    (tendsto_nhds_unique (cp.symm.continuous.continuousAt.tendsto.comp
      (continuous.continuousAt.tendsto.comp w)) h₁)
  obtain ⟨i,e⟩ := separates eq j
  obtain ⟨b,hb⟩ := hr a i
  exact ⟨b, by
    rw [he.nhds_eq_comap, ← map_le_iff_le_comap, hb,e]
    exact tendsto_pi_nhds.mp w j⟩

end Symmetric

lemma avoids {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [WeaklyLocallyCompactSpace A] [T2Space B] {f : A → B}
    (hp : IsProperMap (Set.rangeFactorization f)) (a : A) :
    f a ∉ closure (closure (Set.range f) \ Set.range f) := by
  let p := Set.rangeFactorization f
  have cf : Continuous f := continuous_subtype_val.comp hp.continuous
  obtain ⟨K,hK,s⟩ := exists_compact_superset (hp.isCompact_preimage
    (isCompact_singleton (x := p a)))
  have h : K ∈ 𝓝ˢ (p ⁻¹' {p a}) :=
    mem_of_superset (isOpen_interior.mem_nhdsSet.mpr s) interior_subset
  obtain ⟨t,ht,ht'⟩ := hp.isClosedMap.comap_nhds_le h
  obtain ⟨U,hU,l⟩ := (mem_nhds_subtype _ (p a) _).mp ht
  intro n
  obtain ⟨_,hu,hc,hn⟩ := mem_closure_iff.mp n (interior U) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  refine hn (Set.image_subset_range f K (closure_minimal ?_ (hK.image cf).isClosed
    (isOpen_interior.inter_closure ⟨hu,hc⟩)))
  rintro _ ⟨m, x,rfl⟩
  exact ⟨x,ht' (l (show f x ∈ U from interior_subset m)),rfl⟩
