module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaBranch
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Order

/-!
# An algebraicity lemma for the two half-planes with finite branching

A quantitative version of the usual compactness argument for algebraicity
of a meromorphic function. A function given on finitely many sheets with
branches which continue into one another is algebraic if the possible
singularities are controlled. We use this only for functions given on
closed half-planes with three vertices, quotients of functions analytic
except at vertices, with good limits at all vertices.

Choose a bivariate polynomial of bidegree (n,n), evaluated at
`(z-i)⁻¹` and our function, imposing zeros at the three vertices of each
sheet and at all denominator zeros (including `i`). For the latter impose
jets of length O(n) *after clearing denominators* to compensate for the
poles introduced, yielding in total only O(n) linear conditions.
Then on all sheets the evaluation must be zero: otherwise the maximum
principle gives constancy on some sheet. Even if the positive maximum is
on a boundary arc, we can continue to the other side of it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Beta

open Complex Set Filter
open scoped Topology

/-! ## Setup -/

abbrev Box (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Form (n : ℕ) := Box n → ℂ

variable {n : ℕ} {z : ℂ} {b : Bool}

def T (z : ℂ) := (z - I)⁻¹

def sumLM (v : Box n → ℂ) : Form n →ₗ[ℂ] ℂ where
  toFun P := ∑ i, P i * v i
  map_add' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum, mul_assoc]

def eval (t y : ℂ) : Form n →ₗ[ℂ] ℂ := sumLM fun i => t ^ i.1.val * y ^ i.2.val

def clr (z a d : ℂ) : Form n →ₗ[ℂ] ℂ :=
  sumLM fun i => (z-I) ^ (n-i.1.val) * a ^ i.2.val * d ^ (n-i.2.val)

theorem clr_eq (P : Form n) (z a d : ℂ) (hz : z - I ≠ 0) (hd : d ≠ 0) :
    clr z a d P = eval (T z) (a / d) P * ((z-I)*d)^n := by
  unfold clr eval sumLM
  dsimp [T]
  erw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_sub₀ (z-I) hz (Nat.lt_succ_iff.mp i.1.isLt), pow_sub₀ d hd (Nat.lt_succ_iff.mp i.2.isLt)]
  rw [inv_pow, div_pow, mul_pow]
  field_simp

private theorem ident {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f (reg b))
    (hc : ContinuousOn f (plane b)) (hz : z ∈ reg b) (he : f =ᶠ[𝓝 z] 0) :
    EqOn f 0 (plane b) := by
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (preconnected_reg b) hz he
  have h' : reg b ⊆ plane b ∩ f ⁻¹' {0} := fun _ hz => ⟨hz.1, h hz⟩
  have hl := closure_minimal h' (hc.preimage_isClosed_of_isClosed (closed_plane b) isClosed_singleton)
  rw [closure_reg] at hl
  exact fun _ hx => (hl hx).2

open Params (infLimit)

private theorem compact {s : Set ℂ} (hc : IsClosed s) (hs : s ⊆ reg b)
    (hi : ∀ᶠ z in infLimit b, z ∉ s) : IsCompact s := by
  obtain ⟨k,hk,hks⟩ := mem_cocompact.mp (eventually_inf_principal.mp hi)
  exact hk.of_isClosed_subset hc fun z hz => by_contra fun hn => hks hn (hs hz) hz

/-- One function element on one closed half-plane. -/
structure Plate where
  b : Bool
  a : ℂ → ℂ
  d : ℂ → ℂ
  aa : AnalyticOnNhd ℂ a (reg b)
  ad : AnalyticOnNhd ℂ d (reg b)
  ca : ContinuousOn a (plane b)
  cd : ContinuousOn d (plane b)
  aInf : ℂ
  dInf : ℂ
  ia : Tendsto a (infLimit b) (𝓝 aInf)
  id : Tendsto d (infLimit b) (𝓝 dInf)
  d0 : d 0 ≠ 0
  d1 : d 1 ≠ 0
  di : dInf ≠ 0

namespace Plate

variable (X : Plate)

def den (z : ℂ) := (z-I)*X.d z

theorem den0 : X.den 0 ≠ 0 := mul_ne_zero (by simp) X.d0

theorem den1 : X.den 1 ≠ 0 := mul_ne_zero
  (sub_ne_zero.mpr (fun h => by simpa using congrArg im h)) X.d1

theorem aden : AnalyticOnNhd ℂ X.den (reg X.b) :=
  (analyticOnNhd_id.sub analyticOnNhd_const).mul X.ad

theorem cden : ContinuousOn X.den (plane X.b) :=
  (continuousOn_id.sub continuousOn_const).mul X.cd

theorem iden : ∀ᶠ z in infLimit X.b, X.den z ≠ 0 := by
  have h : ∀ᶠ z in infLimit X.b, z ≠ I :=
    mem_inf_of_left (isCompact_singleton (x := I)).compl_mem_cocompact
  filter_upwards [h, X.id.eventually (eventually_ne_nhds X.di)] with z hz hd using
    mul_ne_zero (sub_ne_zero.mpr hz) hd

def poles := plane X.b ∩ X.den ⁻¹' {0}

theorem poles_reg : X.poles ⊆ reg X.b := by
  rintro z ⟨hz,e⟩
  exact ⟨hz, by rintro rfl; exact X.den0 e, by rintro rfl; exact X.den1 e⟩

theorem den_nonzero (hz : z ∈ reg X.b) : ¬X.den =ᶠ[𝓝 z] 0 := fun he =>
  X.den0 (ident X.aden X.cden hz he (by cases X.b <;> simp [plane]))

theorem den_eventually (hz : z ∈ reg X.b) : ∀ᶠ u in 𝓝[≠] z, X.den u ≠ 0 :=
  (X.aden z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left (X.den_nonzero hz)

theorem finite_poles : X.poles.Finite := by
  have hc : IsCompact X.poles := compact
    (X.cden.preimage_isClosed_of_isClosed (closed_plane _) isClosed_singleton)
    X.poles_reg (X.iden.mono fun _ h hx => h hx.2)
  refine hc.finite (isDiscrete_iff_nhdsNE.mpr fun z hz => ?_)
  rw [inf_principal_eq_bot]
  exact (X.den_eventually (X.poles_reg hz)).mono fun _ h hx => h hx.2

instance : Fintype X.poles := X.finite_poles.fintype

def num : Form n →ₗ[ℂ] (ℂ → ℂ) := LinearMap.pi fun z => clr z (X.a z) (X.d z)

theorem anum (P : Form n) (hz : z ∈ reg X.b) : AnalyticAt ℂ (X.num P) z := by
  have ha := X.aa z hz
  have hd := X.ad z hz
  change AnalyticAt ℂ (fun z => X.num P z) z
  simp only [num, clr, sumLM, LinearMap.pi_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  fun_prop

def H (z : ℂ) : Form n →ₗ[ℂ] ℂ :=
  (X.den z ^ n)⁻¹ • clr z (X.a z) (X.d z)

theorem H_eq (P : Form n) (hz : X.den z ≠ 0) :
    X.H z P = eval (T z) (X.a z / X.d z) P := by
  obtain ⟨hz,hd⟩ := mul_ne_zero_iff.mp hz
  rw [H, LinearMap.smul_apply, clr_eq _ _ _ _ hz hd]
  unfold den; rw [smul_eq_mul, ← div_eq_inv_mul]
  field_simp

def ord (z : ℂ) := analyticOrderNatAt X.den z

abbrev Conditions (n : ℕ) :=
  Fin 3 ⊕ Σ z : X.poles, Fin (X.ord z * n + 1)

def jet (z : X.poles) (j : ℕ) : Form n →ₗ[ℂ] ℂ where
  toFun P := iteratedDeriv j (X.num P) z
  map_add' P Q := by
    rw [map_add]
    exact iteratedDeriv_add (X.anum _ (X.poles_reg z.prop)).contDiffAt
      (X.anum _ (X.poles_reg z.prop)).contDiffAt
  map_smul' c P := by
    rw [map_smul]
    exact iteratedDeriv_const_mul _ (X.anum _ (X.poles_reg z.prop)).contDiffAt

def system : Form n →ₗ[ℂ] (X.Conditions n → ℂ) := LinearMap.pi (
  Sum.elim ![X.H 0, X.H 1, eval 0 (X.aInf / X.dInf)] (fun i => X.jet i.1 i.2))

variable {X} {P : Form n} (hs : X.system P = 0)
include hs

theorem H_ana (hz : z ∈ reg X.b) : AnalyticAt ℂ (fun z => X.H z P) z := by
  change AnalyticAt ℂ (fun z => (X.den z ^ n)⁻¹ * X.num P z) z
  by_cases hp : X.den z = 0
  swap
  · exact (((X.aden z hz).pow n).inv (pow_ne_zero n hp)).mul (X.anum P hz)
  have hjet : ∀ i < X.ord z * n + 1, iteratedDeriv i (X.num P) z = 0 :=
    fun i hi => congrFun hs (.inr ⟨⟨z,hz.1,hp⟩,i,hi⟩)
  obtain ⟨g,hg,eg⟩ := (natCast_le_analyticOrderAt (X.anum P hz)).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (X.anum P hz)).mpr hjet)
  obtain ⟨f,hf,hf0,ef⟩ := (X.aden z hz).analyticOrderAt_ne_top.mp
    (analyticOrderAt_eq_top.not.mpr (X.den_nonzero hz))
  refine (show AnalyticAt ℂ (fun x => (f x ^ n)⁻¹ * (x - z) * g x) z by
    fun_prop (disch := simp [hf0])).congr ?_
  filter_upwards [ef,eg] with x e e'
  rw [e,e', smul_eq_mul, mul_pow, ← pow_mul, mul_inv, smul_eq_mul, pow_succ]
  unfold ord
  by_cases h : x-z = 0
  · simp [h]
  field_simp

theorem H_cont : ContinuousOn (fun z => X.H z P) (plane X.b) := by
  intro z hz
  by_cases hd : X.den z = 0
  · exact (H_ana hs (X.poles_reg ⟨hz,hd⟩)).continuousAt.continuousWithinAt
  refine (((X.cden z hz).pow n).inv₀ (pow_ne_zero n hd)).mul
    (show ContinuousWithinAt (fun z => clr z (X.a z) (X.d z) P) _ z from ?_)
  have ha := X.ca z hz
  have hd := X.cd z hz
  simp only [clr, sumLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ContinuousWithinAt]
  refine tendsto_finsetSum _ fun _ _ => ?_
  exact tendsto_const_nhds.mul ((((tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.sub_const I)).pow _).mul (ha.tendsto.pow _)).mul (hd.tendsto.pow _))

theorem H_inf : Tendsto (fun z => X.H z P) (infLimit X.b) (𝓝 0) := by
  have he : eval 0 (X.aInf / X.dInf) P = 0 := congrFun hs (.inl 2)
  have ht : Tendsto T (infLimit X.b) (𝓝 0) := by
    apply tendsto_inv₀_cobounded.comp (f := (Homeomorph.subRight I))
    rw [Metric.cobounded_eq_cocompact]
    exact Tendsto.mono_left (Homeomorph.subRight I).map_cocompact.le inf_le_left
  suffices Tendsto (fun z => eval (T z) (X.a z / X.d z) P)
      (infLimit X.b) (𝓝 (eval 0 (X.aInf / X.dInf) P)) by
    rw [he] at this
    exact this.congr' (X.iden.mono fun z hz => (X.H_eq P hz).symm)
  simp only [eval, sumLM, LinearMap.coe_mk, AddHom.coe_mk]
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_const_nhds.mul ((ht.pow _).mul ((X.ia.div X.id X.di).pow _))

theorem H_zero : X.H 0 P = 0 := congrFun hs (.inl 0)

theorem H_one : X.H 1 P = 0 := congrFun hs (.inl 1)

theorem H_mem_reg (hz : z ∈ plane X.b) (hn : X.H z P ≠ 0) : z ∈ reg X.b :=
  ⟨hz, by rintro rfl; exact hn (H_zero hs), by rintro rfl; exact hn (H_one hs)⟩

theorem H_max : ∃ z ∈ plane X.b, ∀ u ∈ plane X.b, ‖X.H u P‖ ≤ ‖X.H z P‖ := by
  by_cases h : ∀ u ∈ plane X.b, X.H u P = 0
  · exact ⟨_, real_plane _ 0, fun u hu => by rw [h u hu]; simp⟩
  push Not at h
  obtain ⟨z,hz,hn⟩ := h
  let c := ‖X.H z P‖
  have hc : ‖(0:ℂ)‖ < c := by simpa [c] using norm_pos_iff.mpr hn
  let s := plane X.b ∩ (fun u => ‖X.H u P‖) ⁻¹' Ici c
  have hs' : IsCompact s := by
    apply compact ((H_cont hs).norm.preimage_isClosed_of_isClosed
      (closed_plane _) isClosed_Ici) (b := X.b)
    · exact fun u hu => H_mem_reg hs hu.1 fun h => hc.not_ge (h ▸ (show c ≤ ‖X.H u P‖ from hu.2))
    · exact ((H_inf hs).norm.eventually (gt_mem_nhds hc)).mono fun u h hu =>
        (not_le_of_gt h) hu.2
  obtain ⟨u,hu,hm⟩ := hs'.exists_isMaxOn ⟨z,hz,le_refl c⟩ ((H_cont hs).norm.mono inter_subset_left)
  refine ⟨u, hu.1, fun w hw => ?_⟩
  rcases le_total c ‖X.H w P‖ with h|h
  · exact hm ⟨hw,h⟩
  · exact h.trans hu.2

theorem zero_of_localMax (hz : z ∈ reg X.b)
    (hm : IsLocalMax (fun u => ‖X.H u P‖) z) : X.H z P = 0 := by
  have he := eventually_eq_of_isLocalMax_norm
    ((H_ana hs hz).eventually_analyticAt.mono fun _ h => h.differentiableAt) hm
  have h := ident (f := fun u => X.H u P - X.H z P)
    (fun u hu => (H_ana hs hu).sub analyticAt_const) ((H_cont hs).sub continuousOn_const)
    hz (he.mono fun u hu => sub_eq_zero.mpr hu)
  exact (sub_eq_zero.mp (h (show (0 : ℂ) ∈ plane X.b by cases X.b <;> simp [plane]))).symm.trans
    (H_zero hs)

end Plate

theorem punctured_real (x : ℝ) : Tendsto ofReal (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt)
    (eventually_mem_nhdsWithin.mono fun _ h e => h (ofReal_injective e))

variable {ι : Type*}

def Matches (X : ι → Plate) : Prop :=
  ∀ (i : ι) (x : ℝ), x ≠ 0 → x ≠ 1 → ∃ j,
    (X j).b = (!(X i).b) ∧ (X i).a x / (X i).d x = (X j).a x / (X j).d x

open Plate

section

variable [Fintype ι] {X : ι → Plate} (hm : Matches X)
    {P : Form n} (hs : ∀ i, (X i).system P = 0)

include hm hs

theorem partner (i : ι) {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ j, (X j).b = (!(X i).b) ∧ ∀ᶠ z in 𝓝 (x : ℂ), (X i).H z P = (X j).H z P := by
  let m (j : ι) (z : ℂ) := (X j).b = (!(X i).b) ∧
    (X i).a z / (X i).d z = (X j).a z / (X j).d z
  have h : ∃ᶠ z in 𝓝[≠] (x : ℂ), ∃ j, m j z :=
    (punctured_real x).frequently (((eventually_ne_nhds h0).and (eventually_ne_nhds h1)
      |>.mono (fun y hy => hm i y hy.1 hy.2)).filter_mono nhdsWithin_le_nhds).frequently
  obtain ⟨j,hj⟩ := frequently_exists.mp h
  obtain ⟨_,hb,-⟩ := hj.exists
  have ha (k) := H_ana (hs k) (real_reg _ h0 h1)
  have hd (k) := (X k).den_eventually (real_reg _ h0 h1)
  refine ⟨j,hb, ((ha i).frequently_eq_iff_eventually_eq (ha j)).mp
    ((hj.and_eventually ((hd i).and (hd j))).mono ?_)⟩
  rintro z ⟨⟨-,e⟩,hi,hj⟩
  rw [H_eq _ _ hi, H_eq _ _ hj, e]

omit hm hs in
theorem planes (b : Bool) (z : ℂ) : z ∈ plane b ∨ z ∈ plane (!b) := by
  cases b <;> simp [plane, le_total]

theorem max_zero (i) (hz : z ∈ plane (X i).b)
    (h : ∀ j, ∀ u ∈ plane (X j).b, ‖(X j).H u P‖ ≤ ‖(X i).H z P‖) :
    (X i).H z P = 0 := by
  by_contra hn
  have hr := H_mem_reg (hs i) hz hn
  apply hn
  apply zero_of_localMax (hs i) hr
  by_cases ho : z ∈ plane (!(X i).b)
  swap
  · filter_upwards [(closed_plane _).isOpen_compl.mem_nhds ho] with u hu
    exact h i u ((planes _ _).resolve_right hu)
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := by
    refine ⟨z.re, Complex.ext rfl ?_⟩
    revert ho hz
    cases (X i).b <;> simp [plane] <;> exact fun a b => le_antisymm (by assumption) (by assumption)
  obtain ⟨j, hb, he⟩ := partner hm hs i (x := x)
    (by exact_mod_cast hr.2.1) (by exact_mod_cast hr.2.2)
  filter_upwards [he] with u eu
  rcases planes (X i).b u with hu | hu
  · exact h _ _ hu
  rw [eu]
  exact h j u (by rwa [hb])

theorem vanishes (i : ι) (hz : z ∈ plane (X i).b) : (X i).H z P = 0 := by
  choose g hg hg' using fun i => H_max (hs i)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖(X j).H (g j) P‖) ⟨i, Finset.mem_univ _⟩
  have h (k) (u) (hu : u ∈ plane (X k).b) :=
    (hg' k u hu).trans (hj _ (Finset.mem_univ k))
  have := h i z hz
  rwa [max_zero hm hs j (hg j) h, norm_zero, norm_le_zero_iff] at this

end

private theorem size (X : Plate) : ∃ c : ℕ, ∀ n : ℕ,
    Module.finrank ℂ (X.Conditions n → ℂ) ≤ c * (n+1) := by
  refine ⟨3 + ∑ z : X.poles, (X.ord z + 1), fun n => ?_⟩
  rw [Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_sigma, add_mul, Finset.sum_mul]
  simp only [Fintype.card_fin]
  exact add_le_add (by omega) (Finset.sum_le_sum fun _ _ => by rw [add_mul,mul_add]; omega)

/-- A finite family with boundary matching gives a common algebraic equation. -/
theorem relation [Fintype ι] {X : ι → Plate} (hm : Matches X) :
    ∃ (n : ℕ) (P : Form n), P ≠ 0 ∧ ∀ i z, z ∈ plane (X i).b → (X i).den z ≠ 0 →
      eval (T z) ((X i).a z / (X i).d z) P = 0 := by
  choose c hc using fun i => size (X i)
  let n := ∑ i, c i
  have hk : (LinearMap.pi fun i => (X i).system (n := n)).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin]
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i n)).trans_lt (by
      rw [← Finset.sum_mul]
      change n * _ < _
      nlinarith)
  obtain ⟨P,hs,hp⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨n,P,hp,fun i z hz hd => ?_⟩
  rw [← H_eq _ _ hd]
  exact vanishes hm (fun k => congrFun (LinearMap.mem_ker.mp hs) k) i hz

/-! ## Bounding specialization fibers -/

private theorem roots_small (v : Fin (n+1) → ℂ) (hv : v ≠ 0)
    {A : Type} (f : A → ℂ) (hi : Function.Injective f)
    (he : ∀ x, (∑ i, v i * f x ^ i.val) = 0) :
    Nonempty (A ↪ Fin n) := by
  have hn (e : Fin (n+1) ↪ A) : False := hv
    (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hi.comp e.injective) (fun i => he _))
  cases finite_or_infinite A
  · let := Fintype.ofFinite A
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin]
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (n+1)) ≤ _ from (Fintype.card_fin _).trans_le h)
    exact hn e
  · exact (hn (Fin.valEmbedding.trans (Infinite.natEmbedding A))).elim

theorem eval_bound (P : Form n) (hp : P ≠ 0) :
    ∀ᶠ z in cofinite, Nonempty ({y // eval (T z) y P = 0} ↪ Fin n) := by
  let v (z : ℂ) j := ∑ i, P (i,j) * T z ^ i.val
  obtain ⟨⟨i,j⟩,hij⟩ : ∃ x, P x ≠ 0 := by_contra fun h =>
    hp (funext (fun x => by_contra fun hx => h ⟨x,hx⟩))
  have ht : Function.Injective T := by intro z w h; simpa [T] using h
  have hv : ∀ᶠ z in cofinite, v z ≠ 0 := by
    obtain ⟨e⟩ := roots_small (fun i => P (i,j)) (fun h => hij (congrFun h i))
      (fun z : {z // v z = 0} => T z) (ht.comp Subtype.val_injective) (fun z => congrFun z.prop j)
    apply (show {z | v z = 0}.Finite from Finite.of_injective e e.injective).eventually_cofinite_notMem
  filter_upwards [hv] with z hz
  refine roots_small _ hz _ Subtype.val_injective ?_
  rintro ⟨y,h⟩
  change ∑ i, v z i * y ^ i.val = 0
  rw [← h]
  simp only [eval, sumLM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_prod_type_right]
  simp [v, Finset.sum_mul, mul_assoc]

/-! ## Continuing solutions -/

def OnArc (P : Form n) (a d : ℂ → ℂ) (x : ℝ) : Prop :=
  ∀ᶠ (y : ℝ) in 𝓝[≠] x, d y ≠ 0 ∧ eval (T y) (a y / d y) P = 0

variable {P : Form n} {a d : ℂ → ℂ} {x y : ℝ}

private theorem real_ne (x : ℝ) : (x : ℂ) - I ≠ 0 :=
  sub_ne_zero.mpr fun e => by simpa using congrArg im e

theorem OnArc.move (h : OnArc P a d x) (ha : AnalyticOnNhd ℂ a (reg b))
    (hd : AnalyticOnNhd ℂ d (reg b)) (hx : (x : ℂ) ∈ reg b) (hy : (y : ℂ) ∈ reg b) :
    OnArc P a d y := by
  let F z := clr z (a z) (d z) P
  have hF : AnalyticOnNhd ℂ F (reg b) := by
    intro z hz
    have := ha z hz
    have := hd z hz
    simp only [F, clr, sumLM, LinearMap.coe_mk, AddHom.coe_mk]
    fun_prop
  have hfx : ∀ᶠ (t : ℝ) in 𝓝[≠] x, F t = 0 := by
    filter_upwards [h] with t ht
    rw [show F t = _ from clr_eq _ _ _ _ (real_ne t) ht.1, ht.2, zero_mul]
  have hf := hF.eqOn_zero_of_preconnected_of_frequently_eq_zero (preconnected_reg b)
    hx ((punctured_real x).frequently hfx.frequently)
  have he (z : ℝ) (hz : (z : ℂ) ∈ reg b) : ∀ᶠ (t : ℝ) in 𝓝[≠] z, (t : ℂ) ∈ reg b :=
    (punctured_real z).eventually (((eventually_ne_nhds hz.2.1).and
      (eventually_ne_nhds hz.2.2)).filter_mono nhdsWithin_le_nhds)
      |>.mono fun t ht => ⟨real_plane _ _, ht⟩
  have hdy : ∀ᶠ z in 𝓝[≠] (y : ℂ), d z ≠ 0 := by
    refine (hd _ hy).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e => ?_
    obtain ⟨t,ht,hn,-⟩ := ((he x hx).and h).exists
    exact hn (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (preconnected_reg b) hy e ht)
  filter_upwards [he y hy, (punctured_real y).eventually hdy] with t ht hd
  exact ⟨hd, (mul_eq_zero.mp ((clr_eq _ _ _ _ (real_ne t) hd).symm.trans (hf ht))).resolve_right
    (pow_ne_zero _ (mul_ne_zero (real_ne t) hd))⟩

theorem OnArc.congr {a' d' : ℂ → ℂ} (h : OnArc P a d x)
    (he : ∀ᶠ (t : ℝ) in 𝓝 x, a t = a' t ∧ d t = d' t) : OnArc P a' d' x := by
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,h] with t e ht
  rwa [← e.1, ← e.2]

theorem onArc_collision {ι : Type*} [Fintype ι]
    (a : ℕ → ℂ → ι → ℂ) (d : ℕ → ℂ → ℂ)
    (h : ∀ i, ∃ (n : ℕ) (P : Form n), P ≠ 0 ∧ ∀ k,
      OnArc P (fun z => a k z i) (d k) x) :
    ∃ k l, k ≠ l ∧ ∃ (z c : ℂ), a k z = c • a l z := by
  classical
  choose n P hp he using h
  let K := Fin (Fintype.card ((i : ι) → Fin (n i)) + 1)
  have he' := eventually_all.mpr fun k : K =>
    eventually_all.mpr fun i => (show ∀ᶠ _ in _, _ from he i k)
  have hb := eventually_all.mpr fun i => (punctured_real x).eventually
    ((eval_bound (P i) (hp i)).filter_mono (nhdsNE_le_cofinite _))
  obtain ⟨z,hv,hb'⟩ := (he'.and hb).exists
  let f (k : K) (i : ι) := (hb' i).some ⟨_,(hv k i).2⟩
  obtain ⟨k,l,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [K])
  refine ⟨k,l,fun h => hne (Fin.ext h),z,d k z / d l z,?_⟩
  funext i
  have heq : a k z i / d k z = a l z i / d l z :=
    congrArg Subtype.val ((hb' i).some.injective (congrFun e i))
  rw [(div_eq_iff (hv k i).1).mp heq, Pi.smul_apply, smul_eq_mul]
  ring

end OAI.NumberTheory.Transcendence.Exponential.Beta
