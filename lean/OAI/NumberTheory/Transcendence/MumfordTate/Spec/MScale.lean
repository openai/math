module

public import OAI.NumberTheory.Transcendence.Shared.IsPoly
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Sector

open Asymptotics Finset Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
open Polynomial

private lemma univar {f : ℝ → ℝ} (hf : IsPoly ℝ f) :
    ∃ p : ℝ[X], ∀ x, p.eval x = f x := by
  refine hf.induction_on (P := fun f => ∃ p : ℝ[X], ∀ x, p.eval x = f x)
    (fun a => ⟨C a, fun _ => eval_C⟩) ?_ ?_
  · intro g h ig ih
    obtain ⟨p, hp⟩ := ig
    obtain ⟨q, hq⟩ := ih
    exact ⟨p + q, fun x => by rw [eval_add, hp, hq]⟩
  · intro L g ig
    obtain ⟨p, hp⟩ := ig
    refine ⟨X * C (L 1) * p, fun x => ?_⟩
    rw [eval_mul, eval_mul, eval_X, eval_C, hp, ← smul_eq_mul x, ← map_smul, smul_eq_mul, mul_one]
    rfl

private lemma degree_test {p : ℝ[X]} {d : ℤ}
    (h : (fun t => p.eval t) =O[atTop] (fun t => t ^ d))
    (m : ℕ) (hm : d < m) : p.degree < m := by
  rw [← degree_X_pow (R := ℝ), ← p.div_tendsto_atTop_zero_iff_degree_lt _
    (pow_ne_zero m X_ne_zero)]
  simp_rw [eval_pow, eval_X, div_eq_mul_inv]
  apply (h.mul (isBigO_refl (fun t => (t^m)⁻¹) atTop)).trans_tendsto
  refine (tendsto_zpow_atTop_zero (sub_neg.mpr hm)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [zpow_sub₀ ht.ne', zpow_natCast, div_eq_mul_inv]

/-- Universal interpolation rule using the degree determined by a growth bound. -/
lemma interpolate [FiniteDimensional ℝ E] (d : ℤ) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ → ℝ) (L : ℝ → ℝ),
      (∀ x ∈ s, 1 ≤ x ∧ Tendsto (fun t => (t ^ d)⁻¹ * c x t) atTop (𝓝 (L x))) ∧
      ∀ f : ℝ → E, IsPoly ℝ f → f =O[atTop] (fun t => t ^ d) →
        ∀ t, f t = ∑ x ∈ s, c x t • f x := by
  classical
  obtain ⟨s, hs, hn⟩ := (Set.Ici_infinite (1:ℝ)).exists_subset_card_eq (d+1).toNat
  refine ⟨s, fun x t => (Lagrange.basis s id x).eval t,
    fun x => (Lagrange.basis s id x).leadingCoeff, ?_, ?_⟩
  · intro x hx
    refine ⟨hs hx, ?_⟩
    have hs' := card_pos.mpr (show s.Nonempty from ⟨x, hx⟩)
    have he : d = ↑(#s - 1 : ℕ) := by omega
    rw [he]
    simpa only [eval_pow, eval_X, div_eq_inv_mul, leadingCoeff_X_pow, inv_one, one_mul, zpow_natCast]
      using (Lagrange.basis s id x).div_tendsto_atTop_leadingCoeff_div_of_degree_eq
        (X ^ (#s-1)) (by rw [Lagrange.degree_basis (Set.injOn_id _) hx, degree_X_pow])
  · intro f hf hg t
    let b := Module.finBasis ℝ E
    apply b.ext_elem
    intro i
    let L := (b.coord i).toContinuousLinearMap
    change L (f t) = L _
    obtain ⟨p, hp⟩ := univar ((IsPoly.clm L).comp hf)
    have hd : p.degree < #s := degree_test
      (by simp_rw [hp]; exact (L.isBigO_comp f atTop).trans hg) _ (by omega)
    calc
      _ = p.eval t := (hp t).symm
      _ = _ := by
        rw [Lagrange.eq_interpolate (Set.injOn_id _) hd]
        simp [Lagrange.interpolate_apply, eval_finsetSum, hp, mul_comm]

end

variable {α : Type*} {l : Filter α}

/-- Polynomial maps at exponential precision. -/
private lemma perturb {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : G → E} (hp : IsPoly ℝ p)
    {T : α → ℝ} (hT : Tendsto T l atTop)
    {x x' : α → G} (hx : x =O[l] T) (hx' : x' =O[l] T)
    (hd : (fun a => x a - x' a) =O[l] fun a => Real.exp (-T a))
    {D : α → ℝ} {n : ℕ} (hD : D =O[l] (fun a => T a ^ n)) :
    Tendsto (fun a => D a • (p (x a) - p (x' a))) l (𝓝 0) := by
  obtain ⟨m, g, hg, he⟩ := hp.homogenize
  let r a := (T a ^ 2)⁻¹
  have hr : Tendsto r l (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hT).inv_tendsto_atTop
  let y (x : α → G) (a : α) := (r a, r a • x a)
  have hy {x : α → G} (h : x =O[l] T) : Tendsto (y x) l (𝓝 (0,0)) := by
    refine hr.prodMk_nhds (((isBigO_refl r l).smul h).trans_tendsto ?_)
    refine hT.inv_tendsto_atTop.congr' ?_
    filter_upwards [hT.eventually_gt_atTop 0] with a ha
    simp only [smul_eq_mul, r, Pi.inv_apply]
    field_simp
  have h : (fun a => g (y x a) - g (y x' a)) =O[l] fun a => Real.exp (-T a) := by
    apply ((hg.analyticAt _).hasStrictFDerivAt.isBigO_sub.comp_tendsto
      ((hy hx).prodMk_nhds (hy hx'))).trans
    simpa [Function.comp_def, y, ← smul_sub] using
      (isBigO_zero (E' := ℝ) ..).prod_left ((hr.isBigO_one ℝ).smul hd)
  have hs := (hD.mul (isBigO_refl (fun a => T a ^ (2*m)) l)).smul h
  simp only [smul_eq_mul, ← pow_add] at hs
  have ht := hs.trans_tendsto ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero _).comp hT)
  refine ht.congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with a ha
  simp only [y, he, ← smul_sub, ← mul_smul, r, inv_pow, ← pow_mul]
  rw [mul_inv_cancel_right₀ (pow_ne_zero _ ha.ne')]

variable {r ι : Type} [DecidableEq r]

/-- Multiplicative scale in level parameters. -/
def mon (s : Finset ι) (d : ι → ℤ) (t : ι → ℝ) : ℝ :=
  ∏ j ∈ s, t j ^ d j

/-- Multiplication on an index set. -/
def dil (I : Finset r) (a : ℝ) (y : r → ℝ) : r → ℝ :=
  fun i => if i ∈ I then a * y i else y i

/-- Iterated dilation (deep heights). -/
def heights (S : ι → Finset r) (s : Finset ι) (t : ι → ℝ) (u : r → ℝ) : r → ℝ :=
  fun i => (∏ j ∈ s, if i ∈ S j then t j else 1) * u i

def Small (q : r → ℂ) (y : r → ℝ) : Prop :=
  ∀ i, ‖q i‖ ≤ Real.exp (-(2 * Real.pi * y i))

def Above (c : ℝ) (y : r → ℝ) : Prop := ∀ i, c < y i

variable {S : ι → Finset r} {s : Finset ι} {t : ι → ℝ} {u : r → ℝ}

lemma heights_dil (I : Finset r) (a : ℝ) :
    heights S s t (dil I a u) = dil I a (heights S s t u) := by
  ext i; simp only [dil, heights]; split
  · exact mul_left_comm ..
  · rfl

lemma heights_empty : heights S ∅ t u = u := by ext; simp [heights]

lemma heights_insert [DecidableEq ι] {j : ι} (hj : j ∉ s) :
    heights S (insert j s) t u = dil (S j) (t j) (heights S s t u) := by
  ext i; simp [dil, heights, prod_insert hj, mul_assoc, ite_mul]

lemma heights_congr {t' : ι → ℝ} (h : ∀ j ∈ s, t j = t' j) :
    heights S s t u = heights S s t' u := by
  funext i
  exact congrArg (· * u i) (prod_congr rfl (fun j hj => by rw [h j hj]))

lemma heights_above {c : ℝ} (hc : 0 ≤ c) (ht : ∀ j ∈ s, 1 ≤ t j) (hu : Above c u) :
    Above c (heights S s t u) :=
  fun i => (hu i).trans_le (le_mul_of_one_le_left (hc.trans (hu i).le)
    (one_le_prod₀ (fun j hj => by split <;> simp [ht j hj])))

lemma Above.dil {c : ℝ} (hu : Above c u) (hc : 0 ≤ c) {a : ℝ} (ha : 1 ≤ a) (I : Finset r) :
    Above c (Sector.dil I a u) :=
  fun i => by
    unfold Sector.dil
    split
    · exact (hu i).trans_le (le_mul_of_one_le_left (hc.trans (hu i).le) ha)
    · exact hu i

lemma mon_pos {d : ι → ℤ} (ht : ∀ j ∈ s, 0 < t j) : 0 < mon s d t :=
  prod_pos fun j hj => zpow_pos (ht j hj) _

lemma mon_insert [DecidableEq ι] {j : ι} {d : ι → ℤ} (hj : j ∉ s) :
    mon (insert j s) d t = t j ^ d j * mon s d t := prod_insert hj

/-- Level parameters diverge. -/
def Deep (s : Finset ι) (t : α → ι → ℝ) (l : Filter α) : Prop :=
  ∀ j ∈ s, Tendsto (t · j) l atTop

lemma Deep.large {t : α → ι → ℝ} (h : Deep s t l) (b : ℝ) :
    ∀ᶠ a in l, ∀ j ∈ s, b < t a j :=
  (eventually_all_finset s).mpr fun j hj => (h j hj).eventually_gt_atTop b

lemma Deep.product {t : α → ι → ℝ} (h : Deep s t l) (hs : s.Nonempty) :
    Tendsto (fun a => ∏ j ∈ s, t a j) l atTop := by
  obtain ⟨j, hj⟩ := hs
  apply tendsto_atTop_mono' l _ (h j hj)
  filter_upwards [h.large 1] with a ha
  simpa using prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hj)
    (fun k hk => by rw [mem_singleton] at hk; subst k; exact zero_le_one.trans (ha j hj).le)
    (fun j hj _ => (ha j hj).le) (f := t a)

lemma Deep.mon_inv {t : α → ι → ℝ} (h : Deep s t l) (d : ι → ℤ) :
    ∃ n : ℕ, (fun a => (mon s d (t a))⁻¹) =O[l] (fun a => (∏ j ∈ s, t a j) ^ n) := by
  let n := s.sup (fun j => (-d j).toNat)
  refine ⟨n, IsBigO.of_bound 1 ?_⟩
  filter_upwards [h.large 1] with a ha
  rw [mon, ← prod_inv_distrib, one_mul, ← prod_pow, norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j hj
  rw [← zpow_neg, ← zpow_natCast, norm_zpow, norm_zpow]
  apply zpow_le_zpow_right₀ ((ha j hj).le.trans (le_abs_self _))
  have : (-d j).toNat ≤ n := le_sup (f := fun j => (-d j).toNat) hj
  omega

variable [Fintype r]

lemma Deep.heights {t : α → ι → ℝ} (h : Deep s t l) {u : α → r → ℝ} {u₀ : r → ℝ}
    (hu : Tendsto u l (𝓝 u₀)) :
    (fun a => Sector.heights S s (t a) (u a)) =O[l] (fun a => ∏ j ∈ s, t a j) := by
  apply isBigO_pi.mpr
  intro i
  have hp : (fun a => ∏ j ∈ s, if i ∈ S j then t a j else 1) =O[l]
      (fun a => ∏ j ∈ s, t a j) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [h.large 1] with a ha
    rw [one_mul, norm_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => by
      split
      · exact le_rfl
      · rw [norm_one]
        exact (ha j hj).le.trans (le_abs_self _)
  simpa [Sector.heights] using hp.mul ((tendsto_pi_nhds.mp hu i).isBigO_one ℝ)

omit [DecidableEq r] in
lemma event_above {u : α → r → ℝ} {u₀ : r → ℝ} {c : ℝ}
    (hu : Tendsto u l (𝓝 u₀)) (hu₀ : Above c u₀) : ∀ᶠ a in l, Above c (u a) :=
  eventually_all.mpr fun i => (tendsto_pi_nhds.mp hu i).eventually (lt_mem_nhds (hu₀ i))

private def reset (I : Finset r) (q : r → ℂ) : r → ℂ :=
  fun i => if i ∈ I then 0 else q i

omit [Fintype r] in
private lemma reset_small {I : Finset r} {q : r → ℂ} {y : r → ℝ} {a : ℝ}
    (h : Small q (dil I a y)) (b : ℝ) : Small (reset I q) (dil I b y) := by
  intro i
  by_cases hi : i ∈ I
  · rw [reset, ite_eq_left hi, norm_zero]; exact Real.exp_nonneg _
  simpa [dil, reset, hi] using h i

omit [Fintype r] in
private lemma tends_reset {I : Finset r} {q : α → r → ℂ}
    (h : Tendsto q l (𝓝 0)) : Tendsto (fun a => reset I (q a)) l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : i ∈ I
  · simp [reset, hi, tendsto_const_nhds]
  · simpa [reset, hi] using tendsto_pi_nhds.mp h i

/-- Polynomial in x,y and analytic parameters. -/
def Good (f : (r → ℂ) → (r → ℝ) → (r → ℝ) → E) : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (m : (r → ℂ) → G) (p : G × (r → ℝ) × (r → ℝ) → E),
      AnalyticAt ℝ m 0 ∧ IsPoly ℝ p ∧ ∀ q x y, f q x y = p (m q, x, y)

variable {f : (r → ℂ) → (r → ℝ) → (r → ℝ) → E}

private lemma reset_cost (hf : Good f)
    (hs : s.Nonempty) {I : Finset r} (hI : ∀ j ∈ s, I ⊆ S j) (d : ι → ℤ)
    {q : α → r → ℂ} {x u : α → r → ℝ} {x₀ u₀ : r → ℝ} {t : α → ι → ℝ}
    (hq : Tendsto q l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀)) (hu : Tendsto u l (𝓝 u₀))
    (hu₀ : Above 1 u₀)
    (ht : Deep s t l)
    (hsm : ∀ᶠ a in l, Small (q a) (heights S s (t a) (u a))) :
    Tendsto (fun a => (mon s d (t a))⁻¹ •
      (f (q a) (x a) (heights S s (t a) (u a)) -
        f (reset I (q a)) (x a) (heights S s (t a) (u a)))) l (𝓝 0) := by
  obtain ⟨G, _, _, m, p, hm, hp, he⟩ := hf
  simp_rw [he]
  let T a := ∏ j ∈ s, t a j
  have hT : Tendsto T l atTop := ht.product hs
  have h1 : (fun _ : α => (1:ℝ)) =O[l] T := IsBigO.of_bound 1 (by
    filter_upwards [hT.eventually_ge_atTop 1] with a ha
    rw [norm_one, one_mul]; exact ha.trans (le_abs_self _))
  have bound {q : α → r → ℂ} (hq : Tendsto q l (𝓝 0)) :
      (fun a => (m (q a), x a, heights S s (t a) (u a))) =O[l] T :=
    (((hm.continuousAt.tendsto.comp hq).isBigO_one ℝ).trans h1).prod_left
      (((hx.isBigO_one ℝ).trans h1).prod_left (ht.heights hu))
  have hq' := tends_reset (I := I) hq
  obtain ⟨n, hn⟩ := ht.mon_inv d
  refine perturb hp hT (bound hq) (bound hq') ?_ hn
  simp only [Prod.mk_sub_mk, sub_self]
  refine IsBigO.prod_left ?_ (isBigO_zero ..)
  refine (hm.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hq.prodMk_nhds hq')).trans ?_
  refine isBigO_pi.mpr fun i => IsBigO.of_bound 1 ?_
  filter_upwards [hsm, event_above hu hu₀, hT.eventually_ge_atTop 0] with a ha hu' hT'
  simp only [Function.comp_apply, Pi.sub_apply, reset, one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  split
  case isFalse => simp; exact Real.exp_nonneg _
  rename_i hi
  rw [sub_zero]
  refine (ha i).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have he' : (∏ j ∈ s, if i ∈ S j then t a j else 1) = T a :=
    prod_congr rfl fun j hj => ite_eq_left (hI j hj hi)
  rw [heights, he']
  have h := le_mul_of_one_le_right hT' (hu' i).le
  exact h.trans (le_mul_of_one_le_left (hT'.trans h) (by linarith [Real.two_le_pi]))

lemma dil_isPoly (I : Finset r) :
    IsPoly ℝ (fun b : ℝ × (r → ℝ) => dil I b.1 b.2) := by
  apply IsPoly.pi_iff.mpr
  intro i
  by_cases h : i ∈ I <;> simp only [dil, h, ↓reduceIte]
  · exact IsPoly.id.fst.mul (IsPoly.id.snd.apply i)
  · exact IsPoly.id.snd.apply i

lemma Good.dil_poly (hf : Good f) (q : r → ℂ) (x y : r → ℝ) (I : Finset r) :
    IsPoly ℝ (fun b => f q x (dil I b y)) := by
  obtain ⟨G, _, _, m, p, -, hp, he⟩ := hf
  simp_rw [he]
  exact hp.comp (IsPoly.const.prodMk (IsPoly.const.prodMk
    ((dil_isPoly I).comp (IsPoly.id.prodMk IsPoly.const))))

/-- Ray condition at level with index-set I. -/
def Ray (f : (r → ℂ) → (r → ℝ) → (r → ℝ) → E) (c : ℝ) (I : Finset r) (d : ℤ) : Prop :=
  ∀ᶠ q in 𝓝 0, ∀ x y, Above c y → Small q y → (∀ i ∈ I, q i = 0) →
    (fun b => f q x (dil I b y)) =O[atTop] (fun b => b ^ d)

/-- Joint limit value, stated via arbitrary filters. -/
def Limit (f : (r → ℂ) → (r → ℝ) → (r → ℝ) → E)
    (S : ι → Finset r) (s : Finset ι) (d : ι → ℤ)
    (x₀ u₀ : r → ℝ) (v : E) : Prop :=
  ∀ {α : Type} {l : Filter α} {q : α → r → ℂ} {x u : α → r → ℝ} {t : α → ι → ℝ},
    Tendsto q l (𝓝 0) → Tendsto x l (𝓝 x₀) → Tendsto u l (𝓝 u₀) → Deep s t l →
    (∀ᶠ a in l, Small (q a) (heights S s (t a) (u a))) →
      Tendsto (fun a => (mon s d (t a))⁻¹ • f (q a) (x a) (heights S s (t a) (u a))) l (𝓝 v)

variable [FiniteDimensional ℝ E] {d : ι → ℤ} {c : ℝ} {x₀ u₀ : r → ℝ}

/-- Remove the level j with the fastest coordinates and interpolate there. -/
private lemma limit_insert [DecidableEq ι] (hf : Good f) (hc : 1 ≤ c)
    {j : ι} (hj : j ∉ s) (hI : ∀ k ∈ s, S j ⊆ S k) (hR : Ray f c (S j) (d j))
    (ih : ∀ u', Above c u' → ∃ v, Limit f S s d x₀ u' v)
    (hu₀ : Above c u₀) :
    ∃ v, Limit f S (insert j s) d x₀ u₀ v := by
  have hc0 := zero_le_one.trans hc
  obtain ⟨B, C, L, hL, hp⟩ := interpolate (E := E) (d j)
  choose! v hv using fun b hb => ih (dil (S j) b u₀) (hu₀.dil hc0 (hL b hb).1 _)
  refine ⟨∑ b ∈ B, L b • v b, ?_⟩
  intro α l q x u t hq hx hu ht hsm
  have hreset := reset_cost hf (insert_nonempty j s) (I := S j)
    (by simpa using hI) d hq hx hu (fun i => hc.trans_lt (hu₀ i)) ht hsm
  let y a := heights S s (t a) (u a)
  let q' a := reset (S j) (q a)
  let g a b := f (q' a) (x a) (dil (S j) b (y a))
  have ht' : Deep s t l := fun i hi => ht i (mem_insert_of_mem hi)
  have hq' : Tendsto q' l (𝓝 0) := tends_reset hq
  simp_rw [heights_insert hj] at hsm
  have sample b (hb : b ∈ B) :
      Tendsto (fun a => (mon s d (t a))⁻¹ • g a b) l (𝓝 (v b)) := by
    have hbu : Tendsto (fun a => dil (S j) b (u a)) l (𝓝 (dil (S j) b u₀)) :=
      (dil_isPoly _).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu)
    have h := hv b hb hq' hx hbu ht'
    simp_rw [heights_dil] at h
    exact h (hsm.mono fun a ha => reset_small ha b)
  have hsample := tendsto_finsetSum B (fun b hb =>
    ((hL b hb).2.comp (ht j (mem_insert_self _ _))).smul (sample b hb))
  have hm := hreset.add hsample
  rw [zero_add] at hm
  refine hm.congr' ?_
  filter_upwards [hsm, hq'.eventually hR, ht'.large 1, event_above hu hu₀] with a ha hR hta hua
  have ha' : Small (q' a) (y a) := by
    have hy : dil (S j) 1 (y a) = y a := by ext i; simp [dil]
    rw [← hy]
    exact reset_small ha 1
  have hg := hp (g a) (hf.dil_poly _ _ _ _) (hR _ _ (heights_above hc0
    (fun k hk => (hta k hk).le) hua) ha' (fun i hi => ite_eq_left hi)) (t a j)
  rw [heights_insert hj, smul_sub, sub_add, sub_eq_self, sub_eq_zero]
  change (mon _ _ _)⁻¹ • g a (t a j) = _
  rw [hg, mon_insert hj, smul_sum]
  exact sum_congr rfl fun b _ => by
    simp only [Function.comp_apply, ← mul_smul, mul_inv_rev]
    congr 1
    ring

/-- Bootstrap single-level ray estimates to a multi-variable limit. -/
theorem Good.limit [LinearOrder ι] (hf : Good f) (hS : Antitone S) (hc : 1 ≤ c)
    (hu₀ : Above c u₀) (hR : ∀ j ∈ s, Ray f c (S j) (d j)) :
    ∃ v, Limit f S s d x₀ u₀ v := by
  induction s using induction_on_max generalizing u₀ with
  | empty =>
    refine ⟨f 0 x₀ u₀, ?_⟩
    intro α l q x u t hq hx hu _ _
    obtain ⟨G, _, _, m, p, hm, hp, he⟩ := hf
    simp only [mon, prod_empty, inv_one, one_smul, heights_empty, he]
    exact hp.continuous.continuousAt.tendsto.comp
      ((hm.continuousAt.tendsto.comp hq).prodMk_nhds (hx.prodMk_nhds hu))
  | insert j s hj ih =>
    exact limit_insert hf hc (fun h => (hj j h).false) (fun k hk => hS (hj k hk).le)
      (hR j (mem_insert_self _ _)) (fun _ hu => ih hu (fun k hk => hR k (mem_insert_of_mem hk)))
      hu₀

private lemma finite_limit {U : Ultrafilter α} {f : α → ℝ} {c : ℝ}
    (hf : ∀ᶠ a in U, c + 1 ≤ f a) (h : ¬ Tendsto f U atTop) :
    ∃ x, Tendsto f U (𝓝 x) ∧ c < x := by
  rw [tendsto_atTop] at h
  obtain ⟨b,hb⟩ := not_forall.mp h
  have hb' : ∀ᶠ a in U, f a < b := by
    rw [← Ultrafilter.frequently_iff_eventually]
    simpa using hb
  obtain ⟨x,hx,ht⟩ := (isCompact_Icc (a := c+1) (b := b)).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr (show ∀ᶠ a in U, f a ∈ Set.Icc (c+1) b from
      (hf.and hb').mono (fun _ ha => ⟨ha.1, ha.2.le⟩)))
  exact ⟨x, ht, (lt_add_one _).trans_le hx.1⟩

private lemma factor_aux {U : Ultrafilter α} {y : α → r → ℝ}
    (hc : 0 ≤ c) (hy : ∀ᶠ a in U, ∀ i, c + 1 ≤ y a i)
    (I : Finset r) (hI : ∀ i, i ∈ I ↔ Tendsto (y · i) U atTop) :
    ∃ k, ∃ S : Fin k → Finset r, Antitone S ∧ (∀ j, S j ⊆ I) ∧
      ∃ (t : α → Fin k → ℝ) (u : α → r → ℝ) (u₀ : r → ℝ), Deep univ t U ∧
        Tendsto u U (𝓝 u₀) ∧ Above c u₀ ∧ (∀ᶠ a in U, heights S univ (t a) (u a) = y a) := by
  classical
  induction I using strongInductionOn generalizing y with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with hem|hne
    · choose u₀ hu hu₀ using fun i => finite_limit (hy.mono fun _ h => h i)
        ((hI i).not.mp (by simp [hem]))
      refine ⟨0, Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun _ => Fin.elim0), y, u₀,
        (fun i => Fin.elim0 i), tendsto_pi_nhds.mpr hu, hu₀, ?_⟩
      exact Eventually.of_forall fun _ => by rw [univ_eq_empty, heights_empty]
    -- Choose a minimal height among the divergent coordinates; divide by a common scale.
    have hm : ∃ᶠ a in U, ∃ i ∈ I, ∀ j ∈ I, y a i ≤ y a j :=
      (Eventually.of_forall fun a => I.exists_min_image (y a) hne).frequently
    obtain ⟨i, hi⟩ := frequently_exists.mp hm
    have him := hi.exists.choose_spec.1
    let r₀ a := y a i / (c + 1)
    have hr : Tendsto r₀ U atTop := ((hI i).mp him).atTop_div_const (by positivity)
    have he : ∀ᶠ a in U, (r₀ a)⁻¹ * y a i = c + 1 := by
      filter_upwards [hy] with a ha
      rw [inv_div]
      exact div_mul_cancel₀ _ ((by positivity : 0 < c+1).trans_le (ha i)).ne'
    let z a := dil I (r₀ a)⁻¹ (y a)
    have hz : ∀ᶠ a in U, ∀ j, c + 1 ≤ z a j := by
      filter_upwards [he, Ultrafilter.frequently_iff_eventually.mp hi, hy, hr.eventually_gt_atTop 0]
        with a ha hia hya hra j
      simp only [z, dil]
      split
      · rw [← ha]
        exact mul_le_mul_of_nonneg_left (hia.2 _ ‹_›) (by positivity)
      · exact hya _
    let K := { j | Tendsto (z · j) U atTop }.toFinset
    have hK j : j ∈ K ↔ Tendsto (z · j) U atTop := by simp [K]
    have hs : K ⊂ I := by
      constructor
      · intro j hj
        by_contra hn
        have ht := (hK j).mp hj
        simp only [z, dil, ite_eq_right hn] at ht
        exact hn ((hI j).mpr ht)
      · intro h
        obtain ⟨a, he, hx⟩ := (he.and (((hK i).mp (h him)).eventually_gt_atTop (c+1))).exists
        simp [z, dil, him, he] at hx
    obtain ⟨k,S,hS,hK',t,u,u₀,ht,hu,hu₀,hf⟩ := ih K hs hz hK
    have sub j : S j ⊆ I := (hK' j).trans hs.1
    refine ⟨k+1, Fin.cons I S, ?_, ?_, (fun a => Fin.cons (r₀ a) (t a)), u, u₀, ?_, hu, hu₀, ?_⟩
    · simpa [Antitone, Fin.forall_fin_succ, sub] using hS
    · simp [Fin.forall_fin_succ, sub]
    · simpa [Deep, Fin.forall_fin_succ, hr] using ht
    · filter_upwards [hf, hr.eventually_gt_atTop 0] with a ha hra
      funext b
      rw [heights, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      change _ * heights S univ (t a) (u a) b = y a b
      rw [ha]
      by_cases hb : b ∈ I <;> simp [hb, z, dil, hra.ne']

/-- Organized scale factorization along an ultrafilter. -/
lemma factor {U : Ultrafilter α} {y : α → r → ℝ}
    (hc : 0 ≤ c) (hy : ∀ i, Tendsto (y · i) U atTop) :
    ∃ k, ∃ S : Fin k → Finset r, Antitone S ∧
      ∃ (t : α → Fin k → ℝ) (u : α → r → ℝ) (u₀ : r → ℝ), Deep univ t U ∧
        Tendsto u U (𝓝 u₀) ∧ Above c u₀ ∧ (∀ᶠ a in U, heights S univ (t a) (u a) = y a) := by
  obtain ⟨k,S,h,-,hh⟩ := factor_aux hc
    (eventually_all.mpr (fun i => (hy i).eventually_ge_atTop _)) univ (by simp [hy])
  exact ⟨k,S,h,hh⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Sector
