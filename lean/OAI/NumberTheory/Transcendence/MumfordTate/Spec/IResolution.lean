module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IToric
public import Mathlib.Analysis.Analytic.Order
import OAI.NumberTheory.Transcendence.Geo.An.Weierstrass
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch

variable {m n : ℕ}

/-! Bookkeeping Weierstrass preparation and translation in the vertical coordinate.
We use `series` for evaluation of a monic polynomial specified by its lower coefficients. -/

section
variable {A : Type*} [CommRing A]

def series (a : Fin m → A) (z : A) := z^m + ∑ i, a i * z^i.val

lemma series_lead {a : Fin m → A} (ha : ∀ i, a i = 0) (z) : series a z = z^m := by
  simp [series,ha]

lemma series_congr {a b : Fin m → A} (h : ∀ i, a i = b i) (z) :
    series a z = series b z := by rw [funext h]

def term (c : A) (i j : ℕ) : A := c^(i-j) * (i.choose j : A)

lemma term_zero {i j : ℕ} (h : i < j) (c : A) : term c i j = 0 := by
  simp [term,Nat.choose_eq_zero_of_lt h]

@[simp] lemma term_self (i) (c : A) : term c i i = 1 := by simp [term]

def rebase (a : Fin m → A) (c : A) (j : Fin m) :=
  term c m j + ∑ i, a i * term c i j

variable {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]

lemma map_series (f : F) (a : Fin m → A) (z) :
    f (series a z) = series (fun i => f (a i)) (f z) := by simp [series]

lemma map_rebase (f : F) (a : Fin m → A) (c) (j) :
    f (rebase a c j) = rebase (fun i => f (a i)) (f c) j := by simp [rebase,term]

lemma sum_binom (z c : A) (i : ℕ) :
    (z+c)^i = ∑ j ∈ range (i+1), term c i j * z^j := by
  rw [add_pow]
  refine sum_congr rfl (fun j _ => ?_)
  unfold term; ring

lemma sum_binom_pad (z c : A) (i : Fin m) :
    (z+c)^i.val = ∑ j : Fin m, term c i j * z^j.val := by
  rw [sum_binom, Fin.sum_univ_eq_sum_range (fun j => term c i j * z^j)]
  refine sum_subset (range_mono i.isLt) (fun j _ hj => ?_)
  rw [mem_range] at hj
  rw [term_zero (by omega), zero_mul]

lemma sum_binom_last (z c : A) (m : ℕ) :
    (z+c)^m = z^m + ∑ j : Fin m, term c m j * z^j.val := by
  rw [sum_binom, sum_range_succ, term_self, one_mul, add_comm,
    Fin.sum_univ_eq_sum_range (fun j => term c m j * z^j)]

lemma series_translate (a : Fin m → A) (z c) :
    series a (z + c) = series (rebase a c) z := by
  rw [series,series,sum_binom_last,add_assoc]
  simp_rw [sum_binom_pad, mul_sum]
  rw [sum_comm (f:=fun i j : Fin m => a i * (term c i j * z^j.val)), ← sum_add_distrib]
  simp [rebase, add_mul, sum_mul, mul_assoc]

def last (h : 0 < m) : Fin m := ⟨m-1, by omega⟩

lemma rebase_last (a : Fin m → A) (c) (h : 0 < m) :
    rebase a c (last h) = c * m + a (last h) := by
  rw [rebase,Fintype.sum_eq_single (last h)]
  · rw [term_self,mul_one,term,show (last h).val = m-1 from rfl,
      Nat.choose_symm h, Nat.choose_one_right,show m-(m-1)=1 by omega,pow_one]
  · intro i hi
    have : i.val < (last h).val := by have : (last h).val = m-1 := rfl; omega
    rw [term_zero this,mul_zero]

lemma term_at_zero {i j : ℕ} (h : i ≠ j) : term (0:A) i j = 0 := by
  rcases h.lt_or_gt with h | h
  · exact term_zero h _
  · simp [term, zero_pow (show i-j ≠ 0 by omega)]

lemma rebase_zero (a : Fin m → A) : rebase a 0 = a := by
  funext j
  rw [rebase,term_at_zero j.isLt.ne',zero_add,Fintype.sum_eq_single j]
  · simp
  · intro i hi; rw [term_at_zero (fun e => hi (Fin.ext e)),mul_zero]

end

lemma series_order {a : Fin m → ℂ} (h : ∃ i, a i ≠ 0) :
    ∃ k < m, analyticOrderAt (series a) 0 = (k : ℕ∞) := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image {i : Fin m | a i ≠ 0} Fin.val
    (by simpa [Finset.Nonempty] using h)
  simp only [mem_filter,mem_univ,true_and] at hj hmin
  have ha : AnalyticAt ℂ (series a) 0 :=
    (analyticAt_id.pow _).add (analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (analyticAt_id.pow _))
  refine ⟨j,j.isLt,ha.analyticOrderAt_eq_natCast.mpr
    ⟨fun z => z^(m-j.val) + ∑ i, a i * z^(i.val-j.val), ?_, ?_, .of_forall fun z => ?_⟩⟩
  · exact (analyticAt_id.pow _).add (analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (analyticAt_id.pow _))
  · beta_reduce
    rw [zero_pow (by omega),zero_add,Fintype.sum_eq_single j]
    · simpa using hj
    · intro i hi
      by_cases e : a i = 0
      · rw [e,zero_mul]
      · rw [zero_pow (by have := hmin i e; omega),mul_zero]
  · rw [series,sub_zero,smul_eq_mul,mul_add,← pow_add,Nat.add_sub_of_le j.isLt.le,mul_sum]
    refine congrArg _ (sum_congr rfl (fun i _ => ?_))
    rw [mul_left_comm _ (a i) _,← pow_add]
    by_cases e : a i = 0
    · simp [e]
    · rw [Nat.add_sub_of_le (hmin i e)]

lemma series_order_translate (hm : 0 < m) {a : Fin m → ℂ}
    (ha : a (last hm) = 0) (h : ∃ i, a i ≠ 0) (c : ℂ) :
    ∃ k < m, analyticOrderAt (fun z => series a (z + c)) 0 = (k : ℕ∞) := by
  simp_rw [series_translate]
  apply series_order
  by_cases hc : c = 0
  · rwa [hc, rebase_zero]
  · refine ⟨last hm,?_⟩
    rw [rebase_last a c hm, ha, add_zero]
    exact mul_ne_zero hc (by exact_mod_cast hm.ne')

open OAI.NumberTheory.Transcendence.Analytic

def vertical (r : R (n+1)) : ℕ∞ :=
  analyticOrderAt (fun z => r.rep ((split 0).symm (0,z))) 0

lemma vertical_of_rep {r : R (n+1)} {f} (hf : Rep r f) :
    vertical r = analyticOrderAt (fun z => f ((split 0).symm (0,z))) 0 := by
  have ht : Tendsto (fun z => (split (n:=n) 0).symm (0,z)) (𝓝 0) (𝓝 0) :=
    by
      rw [← map_zero (split (n:=n) 0).symm]
      exact ((split 0).symm.continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact analyticOrderAt_congr (hf.ev.comp_tendsto ht)

def poly (a : Fin m → R n) (z : R (n+1)) : R (n+1) :=
  series (fun i => base.pb (a i)) z

lemma rep_poly {a : Fin m → R n} {f : Fin m → E n → ℂ} (ha : ∀ i, Rep (a i) (f i))
    {z : R (n+1)} {g} (hg : Rep z g) :
    Rep (poly a z) (fun w => series (fun i => f i (base w)) (g w)) :=
  (hg.pow _).add (Rep.sum _ (f:=fun i w => f i (base w) * g w ^ i.val)
    (fun i => ((ha i).pb base).mul (hg.pow _)))

lemma poly_order (hm : 0 < m) {a : Fin m → R n}
    (ha : a (last hm) = 0) (h : ∃ i, IsUnit (a i)) (c : ℂ) :
    ∃ k < m, vertical (poly a (coord 0 + K c)) = (k : ℕ∞) := by
  rw [vertical_of_rep (rep_poly (fun i => Rep.self (a i))
    ((Rep.coordinate _).add (Rep.const _)))]
  simp only [base, drop_split_symm, split_symm_apply, HolOs.rep_self]
  obtain ⟨i,hi⟩ := h
  exact series_order_translate hm (a:=fun i => val (a i)) (by simp [ha])
    ⟨i,unit_iff.mp hi⟩ c

theorem prepare {r : R (n+1)} (hr : vertical r = (m : ℕ∞)) :
    ∃ a : Fin m → R n, (∀ i, val (a i) = 0) ∧ Associated (poly a (coord 0)) r := by
  have hana := (Rep.self r).analytic.comp_of_eq
    ((split 0).symm.analyticAt 0) (map_zero _)
  obtain ⟨q,f,hq,hf,hq0,hf0,h⟩ := weierstrass_preparation hana hr
  let a (i) := holGerm 0 (f i)
  have ha (i) : Rep (a i) (f i) := Rep.germ (hf i)
  let u := holGerm 0 (q ∘ split 0)
  have hu : Rep u (fun z => q (split 0 z)) :=
    Rep.germ (hq.comp_of_eq ((split 0).analyticAt 0) (map_zero _))
  refine ⟨a, fun i => (ha i).val_eq.trans (hf0 i), ?_⟩
  have e : r = poly a (coord 0) * u := by
    rw [mul_comm]
    apply (Rep.self r).eq (hu.mul (rep_poly ha (Rep.coordinate _)))
    have ht : Tendsto (split (n:=n) 0) (𝓝 0) (𝓝 (0,0)) := by
      simpa using! (split (n:=n) 0).continuous.tendsto 0
    filter_upwards [ht.eventually h] with z hz
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using! hz
  rw [e]
  apply associated_mul_unit
  rw [unit_iff, hu.val_eq, map_zero]
  exact hq0

lemma poly_fixed {φ : Chart (n+1) (n+1)}
    (h : ∀ s, φ.pb (base.pb s) = base.pb s) (a : Fin m → R n) (z) :
    φ.pb (poly a z) = poly a (φ.pb z) := by
  simp [poly,map_series,h]

lemma poly_lift (φ : Chart n n) (a : Fin m → R n) :
    (lift φ).pb (poly a (coord 0)) = poly (fun i => φ.pb (a i)) (coord 0) := by
  simp [poly,map_series,lift_base_pb,lift_coord_zero]

lemma poly_translate (a : Fin m → R n) (c : R n) :
    poly a (coord 0 + base.pb c) = poly (rebase a c) (coord 0) := by
  simp [poly,series_translate,map_rebase]

lemma depression (hm : 0 < m) (a : Fin m → R n) (ha : ∀ i, val (a i) = 0) :
    ∃ c : R n, val c = 0 ∧ (∀ i, val (rebase a c i) = 0) ∧ rebase a c (last hm) = 0 := by
  let c := -(a (last hm)) * K ((m : ℂ)⁻¹)
  have hc : val c = 0 := by simp [c,ha]
  refine ⟨c,hc,fun i => by rw [map_rebase,hc,rebase_zero]; exact ha i,?_⟩
  have e : (K ((m : ℂ)⁻¹) : R n) * m = 1 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simpa [K] using congrArg (algebraMap ℂ (R n)) (inv_mul_cancel₀ this)
  rw [rebase_last]
  dsimp [c]
  rw [mul_assoc,e,mul_one,neg_add_cancel]

lemma series_scale {A : Type*} [CommRing A] {a b : Fin m → A} {t}
    (h : ∀ i, a i = t ^ (m - i.val) * b i) (z) :
    series a (t * z) = t^m * series b z := by
  rw [series,series,mul_add,mul_pow,mul_sum]
  refine congrArg _ (sum_congr rfl (fun i _ => ?_))
  rw [h,mul_pow,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel i.isLt.le]

lemma poly_scale {a b : Fin m → R n} {t}
    (h : ∀ i, a i = t ^ (m - i.val) * b i) (z) :
    poly a (base.pb t * z) = base.pb t ^ m * poly b z :=
  series_scale (fun i => by rw [h,map_mul,map_pow]) _

lemma poly_scale_far {a b : Fin m → R n} {t}
    (h : ∀ i, a i = t ^ (m - i.val) * b i) (z) {φ : Chart (n+1) (n+1)} {k}
    (he : φ.pb (base.pb t) = φ.pb z * k) (hk : val k = 0) :
    Associated (φ.pb z ^ m) (φ.pb (poly a z)) := by
  let c := fun i => k ^ (m - i.val) * φ.pb (base.pb (b i))
  have hc (i) : φ.pb (base.pb (a i)) = φ.pb z ^ (m - i.val) * c i := by
    rw [h,map_mul,map_pow,map_mul,map_pow,he,mul_pow,mul_assoc]
  rw [poly,map_series]
  have e := series_scale hc 1
  rw [mul_one] at e
  rw [e]
  apply associated_mul_unit
  rw [unit_iff,map_series,map_one,series_lead,one_pow]
  · exact one_ne_zero
  · intro i
    simp [c,hk,zero_pow (show m - i.val ≠ 0 by omega)]

lemma linear_trans {u v : E n} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ L : E n ≃L[ℂ] E n, L u = v := by
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ _ u hu
  let g := LinearEquiv.toSpanNonzeroSingleton ℂ _ v hv
  obtain ⟨L,h⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  refine ⟨LinearEquiv.toContinuousLinearEquiv L, ?_⟩
  specialize h (f 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [f,g] using h.symm

open Metric in
theorem exists_vertical {r : R (n+1)} (hr : r ≠ 0) :
    ∃ (L : E (n+1) ≃L[ℂ] E (n+1)) (m : ℕ), vertical ((linear L).pb r) = m := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (Rep.self r).analytic.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ r.rep (ball 0 ε) := fun _ hz => h hz
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ ball 0 ε, r.rep y ≠ 0 := by
    by_contra! e
    exact hr ((Rep.self r).eq Rep.zero (eventually_of_mem (ball_mem_nhds _ hε) e))
  let A := (split 0).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ (E n) ℂ)
  obtain ⟨L,c,hc⟩ : ∃ (L : E (n+1) ≃L[ℂ] E (n+1)) (c : ℂ), L (A c) = y := by
    by_cases h0 : y = 0
    · exact ⟨.refl ..,0, by simp [h0]⟩
    · have : A 1 ≠ 0 := by
        change (split 0).symm (0,1) ≠ (0 : E (n+1))
        intro e
        have := congrFun e 0
        simp at this
      obtain ⟨L,hL⟩ := linear_trans this h0
      exact ⟨L,1,hL⟩
  let P := L.toContinuousLinearMap.comp A
  let U := P ⁻¹' ball 0 ε
  have hb : AnalyticOnNhd ℂ (r.rep ∘ P) U :=
    fun _ hz => (ha _ hz).comp (P.analyticAt _)
  have hconv : Convex ℝ U :=
    (convex_ball ..).linear_preimage (P.toLinearMap.restrictScalars ℝ)
  have hcu : c ∈ U := by
    change L (A c) ∈ ball 0 ε
    rwa [hc]
  have h0 : (0 : ℂ) ∈ U := by simpa [U] using (mem_ball_self (x:=(0 : E (n+1))) hε)
  have hc0 := (hb c hcu).analyticOrderAt_eq_zero.mpr
    (show r.rep (L (A c)) ≠ 0 from by rwa [hc])
  have hfin := hb.analyticOrderAt_ne_top_of_isPreconnected
    hconv.isPreconnected hcu h0 (by simp [hc0])
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨L,m,?_⟩
  rw [vertical_of_rep ((Rep.self r).pb _)]
  exact hm.symm

/-! ### Resolution -/

variable {S : Type*} {U : Ultrafilter S} {x y : Probe U n} {r t : R n}

def Resolves (x : Probe U n) (r : R n) : Prop :=
  ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Mono (φ.pb r)

lemma Resolves.of_mono (h : Mono r) : Resolves x r :=
  ⟨x,_,Dom.id x,by rwa [id_pb]⟩

lemma Resolves.assoc (h : Resolves x r) (e : Associated r t) : Resolves x t := by
  obtain ⟨z,φ,hd,hm⟩ := h
  exact ⟨z,φ,hd,hm.assoc (e.map φ.pb)⟩

lemma resolves_of_dom {φ} (hd : Dom x φ y) (h : Resolves y (φ.pb r)) :
    Resolves x r := by
  obtain ⟨z,ψ,hd',hm⟩ := h
  exact ⟨z,_,hd.trans hd',by rwa [comp_pb]⟩

def Resolution (U : Ultrafilter S) (n : ℕ) : Prop :=
  ∀ ⦃x : Probe U n⦄, x.Min → ∀ ⦃r⦄, r ≠ 0 → Resolves x r

def Vertical (U : Ultrafilter S) (n m : ℕ) : Prop :=
  ∀ ⦃p : Probe U (n+1)⦄, p.Min → ∀ ⦃f g⦄, vertical f = (m : ℕ∞) → g ≠ 0 →
    Resolves p (f * base.pb g)

/-- Scale the nontrivial lower coefficients so that at least one is a unit. -/
lemma Resolution.scale (res : Resolution U n) (hx : x.Min)
    (a : Fin m → R n) (ha : ∃ i, a i ≠ 0) {g : R n} (hg : g ≠ 0) :
    ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Mono (φ.pb g) ∧
      ∃ (t : R n) (b : Fin m → R n), Mono t ∧
        (∀ i, φ.pb (a i) = t ^ (m - i.val) * b i) ∧ ∃ i, IsUnit (b i) := by
  classical
  let s : Finset (Fin m) := {i | a i ≠ 0}
  have mem (i) : i ∈ s ↔ a i ≠ 0 := by simp [s]
  have hs : s.Nonempty := ha.imp fun _ => (mem _).mpr
  have hnz : g * ∏ i ∈ s, a i ≠ 0 :=
    mul_ne_zero hg (prod_ne_zero_iff.mpr fun i => (mem i).mp)
  -- Resolve simultaneously on the base.
  obtain ⟨y,φ,hd,h⟩ := res hx hnz
  rw [map_mul,map_prod] at h
  have hg' : Mono (φ.pb g) := h.of_dvd (dvd_mul_right _ _)
  have ha' (i) (hi : i ∈ s) : Mono (φ.pb (a i)) :=
    h.of_dvd ((dvd_prod_of_mem (fun i => φ.pb (a i)) hi).trans (dvd_mul_left _ _))
  -- Take roots of monomials, ramifying.
  have hpow : ∀ _ : Fin n, 0 < m.factorial := fun _ => m.factorial_pos
  obtain ⟨z,hz⟩ := refine_power y hpow
  let θ := φ.comp (power hpow)
  have hroot (i) (hi : i ∈ s) :
      ∃ v : R n, Mono v ∧ Associated (v ^ (m - i.val)) (θ.pb (a i)) := by
    unfold θ; rw [comp_pb]
    exact mono_root m.factorial_pos (Nat.dvd_factorial (by omega) (by omega)) (ha' i hi)
  choose! v hv he using hroot
  -- Refine torically to find a least root.
  obtain ⟨w,ψ,hw,hp,j,hj,hmin⟩ :=
    Toric.least (hx.dom (hd.trans hz)) v s hs hv
  let t := ψ.pb (v j)
  have ht : Mono t := hp (hv _ hj)
  have hscale (i) :
      ∃ b, (θ.comp ψ).pb (a i) = t ^ (m - i.val) * b ∧ (i = j → IsUnit b) := by
    by_cases hi : i ∈ s
    · rw [comp_pb]
      have he' := (he _ hi).map ψ.pb
      rw [map_pow] at he'
      by_cases e : i = j
      · subst i
        obtain ⟨u,hu⟩ := he'
        exact ⟨u,hu.symm,fun _ => u.isUnit⟩
      · obtain ⟨b,hb⟩ := (pow_dvd_pow_of_dvd (hmin i hi) _).trans he'.dvd
        exact ⟨b,hb,fun he => (e he).elim⟩
    · have : a i = 0 := not_not.mp (mt (mem i).mpr hi)
      exact ⟨0,by simp [this], fun e => (hi (e.symm ▸ hj)).elim⟩
  choose b hb hu using hscale
  refine ⟨w,_,(hd.trans hz).trans hw, ?_, t,b,ht,hb,j,hu j rfl⟩
  rw [comp_pb, comp_pb]
  exact hp (preserves_power _ hg')

variable {p : Probe U (n+1)} {a : Fin m → R n} {g : R n}

lemma scaled (ih : ∀ k < m, Vertical U n k) (hm : 0 < m) (hx : p.Min)
    (ha : ∀ i, val (a i) = 0) (hz : a (last hm) = 0) (hg : Mono g)
    (ht : Mono t) {b : Fin m → R n} (he : ∀ i, a i = t ^ (m - i.val) * b i)
    (hu : ∃ i, IsUnit (b i)) :
    Resolves p (poly a (coord 0) * base.pb g) := by
  have ht0 : val t = 0 := by
    obtain ⟨i,hi⟩ := hu
    have h := ha i
    rw [he,map_mul,map_pow] at h
    by_contra h'
    exact mul_ne_zero (pow_ne_zero _ h') (unit_iff.mp hi) h
  have hb : b (last hm) = 0 := by
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne)
  by_cases h : ∃ c, Tendsto (fun s => p s 0 / t.rep (base (p s))) U (𝓝 c)
  · -- Vertical over t has a limit; after dilating, the vertical order drops.
    obtain ⟨c,hc⟩ := h
    obtain ⟨y,φ,hd,hf,he'⟩ := dilate hx ht ht0 hc
    apply resolves_of_dom hd
    obtain ⟨k,hk,hord⟩ := poly_order hm hb hu c
    rw [map_mul,hf,poly_fixed hf,he',poly_scale he,mul_comm _ (poly b _),mul_assoc,
      ← map_pow, ← map_mul]
    exact ih k hk (hx.dom hd) hord (mul_ne_zero (pow_ne_zero _ ht.ne) hg.ne)
  · -- Use the inverse ratio. The polynomial becomes a monomial times unit.
    obtain ⟨y,φ,hd,hp,k,hk,h0⟩ := Toric.far hx (mono_coord 0) (mono_base ht)
      (Rep.coordinate 0) ((Rep.self t).pb base) h
    refine ⟨y,φ,hd,?_⟩
    rw [map_mul]
    exact (((hp (mono_coord 0)).pow _).assoc (poly_scale_far he _ hk h0)).mul
      (hp (mono_base hg))

lemma no_lower (res : Resolution U n) (hx : p.Min)
    (ha : ∀ i, a i = 0) (hg : g ≠ 0) :
    Resolves p (poly a (coord 0) * base.pb g) := by
  obtain ⟨y,φ,hd,hm⟩ := res hx.base_min hg
  refine ⟨_,_,hd.lifted,?_⟩
  rw [poly,series_lead (by simp [ha]),map_mul,map_pow,lift_coord_zero,lift_base_pb]
  exact ((mono_coord 0).pow _).mul (mono_base hm)

lemma depressed (res : Resolution U n) (ih : ∀ k < m, Vertical U n k)
    (hm : 0 < m) (hx : p.Min) (ha : ∀ i, val (a i) = 0) (hz : a (last hm) = 0)
    (hg : g ≠ 0) :
    Resolves p (poly a (coord 0) * base.pb g) := by
  by_cases h : ∀ i, a i = 0
  · exact no_lower res hx h hg
  push Not at h
  obtain ⟨y,φ,hd,hg',t,b,ht,he,hu⟩ := res.scale hx.base_min _ h hg
  apply resolves_of_dom hd.lifted
  rw [map_mul,poly_lift,lift_base_pb]
  exact scaled ih hm (hx.dom hd.lifted) (by simp [ha]) (by simp [hz]) hg' ht he hu

lemma Resolution.vertical (res : Resolution U n) : Vertical U n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hx f g hf hg
    obtain ⟨a,ha,he⟩ := prepare hf
    apply Resolves.assoc _ (he.mul_mul (.refl _))
    by_cases hm : 0 < m
    · obtain ⟨c,hc,hb,hz⟩ := depression hm a ha
      obtain ⟨y,φ,hd,hf,he⟩ := translate p hc
      apply resolves_of_dom hd
      rw [map_mul,hf,poly_fixed hf,he,poly_translate]
      exact depressed res ih hm (hx.dom hd) hb hz hg
    · exact no_lower res hx (fun i => by have := i.isLt; omega) hg

/-- Monomialization along a minimal probe. -/
theorem resolution : Resolution U n := by
  induction n with
  | zero =>
    intro x hx r hr
    apply Resolves.of_mono
    apply Normal.unit
    rw [unit_iff]
    intro h
    apply hr
    refine (Rep.self r).eq Rep.zero (.of_forall fun z => ?_)
    rw [Subsingleton.elim z 0]
    exact r.rep_self.trans h
  | succ n ih =>
    intro x hx r hr
    obtain ⟨L,m,h⟩ := exists_vertical hr
    apply resolves_of_dom (dom_linear L x)
    simpa using ih.vertical (hx.dom (dom_linear L x)) h (g:=1) one_ne_zero

/-- Analytic genericity at a minimal probe. -/
theorem Probe.Min.generic (hx : x.Min)
    {f : E n → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in U, f (x s) = 0) :
    ∀ᶠ z in 𝓝 0, f z = 0 := by
  by_cases h0 : holGerm 0 f = 0
  · have hr := Rep.germ hf
    rw [h0] at hr
    exact hr.ev.symm.trans Rep.zero.ev
  obtain ⟨y,φ,hd,hm⟩ := resolution hx h0
  obtain ⟨s,hn,he,hz⟩ := ((hm.on_probe ((Rep.germ hf).pb φ)
    (hx.dom hd)).and (hd.eq.and h)).exists
  exact (hn ((congrArg f he).trans hz)).elim

/-- The combined patch-cleaning lemma for a boundary equation `f`. -/
theorem clean {f : E n → ℂ} (hf : AnalyticAt ℂ f 0)
    (hne : ∀ᶠ s in U, f (x s) ≠ 0) :
    ∃ m ≤ n, ∃ (y : Probe U m) (φ : Chart m n) (J : Finset (Fin m)),
      (∀ᶠ s in U, φ (y s) = x s) ∧
      y.Min ∧ y.Reduced J ∧
      (∀ᶠ z in 𝓝 0, Star J z → f (φ z) ≠ 0) ∧
      (m = n → Dom x φ y) := by
  obtain ⟨m,hm,y,φ,he,hy,hd⟩ := x.exists_min
  have hn : φ.pb (holGerm 0 f) ≠ 0 := by
    intro e
    have hr := (Rep.germ hf).pb φ
    rw [e] at hr
    obtain ⟨s,h0,h1,h2⟩ :=
      ((y.tendsto.eventually (hr.ev.symm.trans Rep.zero.ev)).and (he.and hne)).exists
    exact h2 ((congrArg f h1).symm.trans h0)
  obtain ⟨z,ψ,hψ,h⟩ := resolution hy hn
  obtain ⟨J,w,θ,hθ,hp,hw⟩ := exists_reduced z .univ
  have ht := hψ.trans hθ
  exact ⟨m,hm,w,φ.comp (ψ.comp θ),J,refinement_comp he ht.eq,hy.dom ht,hw,
    (hp h).on_star ((((Rep.germ hf).pb φ).pb ψ).pb θ),
    fun e => (hd e).trans ht⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch
