module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IMonomial
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.Localization.Integer

/-! # Comparing monomials along probes

A toric refinement can make any two monomials comparable for divisibility.
When the exponents were distinct but the two monomials end up associated,
the refinement cuts down the number of relevant coordinates.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch
namespace Toric

variable {n : ℕ} {S : Type*} {U : Ultrafilter S}
  {x y : Probe U n} {J L : Finset (Fin n)} {r t : R n} {a b : Exp n}

def Result (x : Probe U n) (J : Finset (Fin n)) (a b : Exp n) (r t : R n) : Prop :=
  ∃ L ⊆ J, ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Preserves φ J L ∧
    (φ.pb r ∣ φ.pb t ∨ φ.pb t ∣ φ.pb r) ∧
    (J ⊆ L → Associated (φ.pb r) (φ.pb t) → a = b)

lemma Result.flip : Result x J a b r t → Result x J b a t r := by
  rintro ⟨L,hL,y,φ,hd,hp,h,h'⟩
  exact ⟨L,hL,y,φ,hd,hp,h.symm,fun hJ e => (h' hJ e.symm).symm⟩

lemma result_of_le (hr : Associated (mon a) r) (ht : Associated (mon b) t) (hab : a ≤ b) :
    Result x J a b r t := by
  refine ⟨J, le_rfl, x, _, Dom.id x, .id, ?_⟩
  rw [id_pb,id_pb]
  obtain ⟨c,rfl⟩ := exists_add_of_le hab
  rw [mon_add] at ht
  refine ⟨.inl (hr.symm.dvd.trans ((dvd_mul_right _ _).trans ht.dvd)), fun _ h => ?_⟩
  have e : Associated (mon a * mon c) (mon a * 1) := by
    rw [mul_one]; exact ht.trans (hr.trans h).symm
  have hu := associated_one_iff_isUnit.mp (e.of_mul_left (.refl _) (mono_mon a).ne)
  have hc : c = 0 := by
    by_contra hc
    exact unit_iff.mp hu (val_mon hc)
  rw [hc,add_zero]

lemma result_step {φ} {a' b'} (hL : L ⊆ J)
    (hd : Dom x φ y) (hp : Preserves φ J L)
    (he : J ⊆ L → a' = b' → a = b)
    (h : Result y L a' b' (φ.pb r) (φ.pb t)) :
    Result x J a b r t := by
  obtain ⟨T,hT,z,ψ,hd',hp',h1,h2⟩ := h
  refine ⟨T,hT.trans hL,z,_,hd.trans hd',hp.trans hp',?_⟩
  rw [comp_pb,comp_pb]
  exact ⟨h1, fun hJ e => he (hJ.trans hT) (h2 (hL.trans hJ) e)⟩

/-- Substitution on exponents:
old i ↦ (new j)^q * (new i)^d, old j ↦ (new j)^p. -/
def sub (i j : Fin n) (p q d : ℕ) (a : Exp n) (k : Fin n) : ℕ :=
  if k = j then q * a i + p * a j
  else if k = i then d * a i
  else a k

def diff (a b : Exp n) : Finset (Fin n) := {k | a k ≠ b k}

lemma diff_comm (a b : Exp n) : diff a b = diff b a := by ext; simp [diff, ne_comm]

variable {i j : Fin n} {p q d : ℕ}

lemma diff_less (hi : a i = b i + p) (hj : b j = a j + q) (hq : 0 < q) :
    (diff (sub i j p q d a) (sub i j p q d b)).card < (diff a b).card := by
  have e : q * a i + p * a j = q * b i + p * b j := by
    rw [hi, hj, Nat.mul_add,Nat.mul_add,Nat.mul_comm q p]
    omega
  apply Finset.card_lt_card
  constructor
  · intro k hk
    simp only [diff,Finset.mem_filter,Finset.mem_univ,true_and] at *
    intro he
    apply hk
    unfold sub
    split
    · exact e
    · split
      · subst k; rw [he]
      · exact he
  · intro h
    have := @h j (by simp [diff,hj,hq.ne'])
    simp [diff,sub,e] at this

open Finset in
lemma assoc_sub {φ : Chart n n} (hij : i ≠ j)
    (hi : Associated (coord j ^ q * coord i ^ d) (φ.pb (coord i)))
    (hj : φ.pb (coord j) = coord j ^ p)
    (hk : ∀ k, k ≠ i → k ≠ j → φ.pb (coord k) = coord k)
    (a : Exp n) :
    Associated (mon (sub i j p q d a)) (φ.pb (mon a)) := by
  have peel (a : Exp n) :
      mon a = (coord i ^ a i * coord j ^ a j) *
        ∏ k ∈ ((univ.erase i).erase j), coord k ^ a k := by
    rw [mul_assoc,mon, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (show j ∈ univ.erase i from by simp [hij.symm])]
  rw [peel,peel a,map_mul]
  apply Associated.mul_mul
  · rw [map_mul,map_pow,map_pow,hj]
    have e : coord i ^ sub i j p q d a i * coord j ^ sub i j p q d a j =
        (coord j ^ q * coord i ^ d) ^ a i * (coord j ^ p) ^ a j := by
      simp only [sub, ite_eq_right hij, ite_true, pow_add, mul_pow, pow_mul]
      rw [mul_left_comm, ← mul_assoc]
    rw [e]
    exact hi.pow_pow.mul_mul (.refl _)
  · rw [map_prod]
    apply Associated.of_eq
    refine prod_congr rfl fun k hm => ?_
    simp only [mem_erase] at hm
    rw [map_pow,hk _ hm.2.1 hm.1,sub,ite_eq_right hm.1,ite_eq_right hm.2.1]

def block (J : Finset (Fin n)) (i : Fin n) (d : ℕ) := if d = 0 then J.erase i else J

lemma block_le : block J i d ⊆ J := by
  unfold block; split
  · exact Finset.erase_subset _ _
  · exact le_rfl

lemma supp_sub (hij : i ≠ j) (hj : j ∈ J) (ha : Supp J a) :
    Supp (block J i d) (sub i j p q d a) := by
  intro k hk
  have hkj : k ≠ j := by
    rintro rfl; apply hk; unfold block; split
    · exact Finset.mem_erase.mpr ⟨hij.symm,hj⟩
    · exact hj
  rw [sub,ite_eq_right hkj]
  unfold block at hk
  split
  · subst k
    by_cases hd : d = 0
    · simp [hd]
    · rw [ite_eq_right hd] at hk
      rw [ha i hk,Nat.mul_zero]
  · rename_i hki
    apply ha
    intro hm
    apply hk
    split
    · exact Finset.mem_erase.mpr ⟨hki,hm⟩
    · exact hm

lemma block_step (hij : i ≠ j) (hi : i ∈ J) (hne : a i ≠ b i) (hJ : J ⊆ block J i d)
    (he : sub i j p q d a = sub i j p q d b) : a = b := by
  have hd : d ≠ 0 := by
    intro e
    have := hJ hi
    simp [block,e] at this
  have h := congrFun he i
  simp only [sub,ite_eq_right hij,ite_true] at h
  exact (hne (mul_left_cancel₀ hd h)).elim

lemma refine_sub (hx : x.Min) (hij : i ≠ j) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ᶠ s in U, ‖x s i‖ ^ p ≤ ‖x s j‖ ^ q) :
    ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ ∃ d, ∀ a,
      Associated (mon (sub i j p q d a)) (φ.pb (mon a)) := by
  obtain ⟨y,φ,hy,c,hi,hj,hk⟩ := toric_chart hx hij hp hq h
  obtain ⟨d,he⟩ : ∃ d : ℕ, Associated (coord i ^ d) (coord i + K c) := by
    by_cases e : c = 0
    · exact ⟨1,Associated.of_eq (by simp [K,e])⟩
    · refine ⟨0,?_⟩
      rw [pow_zero]
      exact (associated_one_iff_isUnit.mpr (unit_iff.mpr (by simp [e]))).symm
  refine ⟨y,φ,hy,d,assoc_sub hij ?_ ?_ ?_⟩
  · have eq := ((Rep.coordinate i).pb φ).eq
      (((Rep.coordinate j).pow q).mul ((Rep.coordinate i).add (Rep.const c)))
      (.of_forall hi)
    rw [eq]
    exact (Associated.refl _).mul_mul he
  · exact ((Rep.coordinate j).pb φ).eq ((Rep.coordinate j).pow p) (.of_forall hj)
  · exact fun k hki hkj => ((Rep.coordinate k).pb φ).eq (Rep.coordinate k)
      (.of_forall fun _ => hk _ _ hki hkj)

theorem result (hx : x.Min) (ha : Supp J a) (hb : Supp J b)
    (hr : Associated (mon a) r) (ht : Associated (mon b) t) :
    Result x J a b r t := by
  induction hm : (diff a b).card using Nat.strong_induction_on
      generalizing x J a b r t with
  | h m ih =>
  have step {a b r t i j p q} (ha : Supp J a) (hb : Supp J b)
      (hr : Associated (mon a) r) (ht : Associated (mon b) t)
      (hm : (diff a b).card = m)
      (hi : a i = b i + p) (hj : b j = a j + q) (hp : 0 < p) (hq : 0 < q)
      (h : ∀ᶠ s in U, ‖x s i‖ ^ p ≤ ‖x s j‖ ^ q) :
      Result x J a b r t := by
    have hij : i ≠ j := by rintro rfl; omega
    have hiJ : i ∈ J := by by_contra h'; have := ha _ h'; omega
    have hjJ : j ∈ J := by by_contra h'; have := hb _ h'; omega
    obtain ⟨y,φ,hd,d,he⟩ := refine_sub hx hij hp hq h
    have hp' : Preserves φ J (block J i d) := by
      intro u hu
      obtain ⟨c,hc,e⟩ := hu.associated_mon
      exact (normal_mon (supp_sub hij hjJ hc)).assoc ((he c).trans (e.map φ.pb))
    exact result_step block_le hd hp' (block_step hij hiJ (by omega)) (ih _
      ((diff_less hi hj hq).trans_eq hm) (hx.dom hd)
      (supp_sub hij hjJ ha) (supp_sub hij hjJ hb)
      ((he a).trans (hr.map φ.pb)) ((he b).trans (ht.map φ.pb)) rfl)
  by_cases hab : ∀ i, a i ≤ b i
  · exact result_of_le hr ht hab
  by_cases hba : ∀ j, b j ≤ a j
  · exact (result_of_le ht hr hba).flip
  push Not at hab hba
  obtain ⟨i,hi⟩ := hab
  obtain ⟨j,hj⟩ := hba
  obtain ⟨p,hp⟩ := exists_add_of_le hi.le
  obtain ⟨q,hq⟩ := exists_add_of_le hj.le
  by_cases h : ∀ᶠ s in U, ‖x s i‖ ^ p ≤ ‖x s j‖ ^ q
  · exact step ha hb hr ht hm hp hq (by omega) (by omega) h
  · push Not at h
    exact (step hb ha ht hr (by rwa [diff_comm]) hq hp (by omega) (by omega)
      (h.mono fun _ e => e.le)).flip

/-- Compare two normal germs. -/
theorem pair (hx : x.Min) (hr : Normal J r) (ht : Normal J t) :
    ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Preserves φ J J ∧
      (φ.pb r ∣ φ.pb t ∨ φ.pb t ∣ φ.pb r) := by
  obtain ⟨a,ha,ea⟩ := hr.associated_mon
  obtain ⟨b,hb,eb⟩ := ht.associated_mon
  obtain ⟨L,hL,y,φ,hd,hp,h,-⟩ := result hx ha hb ea eb
  exact ⟨y,φ,hd,hp.mono hL,h⟩

/-- Find a least one for divisibility. -/
theorem least (hx : x.Min) {ι : Type*} (r : ι → R n) (s : Finset ι) (hs : s.Nonempty)
    (hr : ∀ i ∈ s, Normal J (r i)) :
    ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Preserves φ J J ∧
      ∃ i ∈ s, ∀ j ∈ s, φ.pb (r i) ∣ φ.pb (r j) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨x,_,Dom.id x,.id,i,by simp,by simp⟩
  | cons i s hi hs ih =>
    obtain ⟨y,φ,hd,hp,j,hj,h⟩ := ih (fun k hk => hr k (by simp [hk]))
    obtain ⟨z,ψ,he,hq,h'⟩ := pair (hx.dom hd) (hp (hr i (by simp))) (hp (hr j (by simp [hj])))
    refine ⟨z,_,hd.trans he,hp.trans hq,?_⟩
    simp only [comp_pb]
    rcases h' with h' | h'
    · refine ⟨i, by simp, fun k hk => ?_⟩
      rcases Finset.mem_cons.mp hk with rfl | hk
      · exact dvd_rfl
      · exact h'.trans (map_dvd ψ.pb (h k hk))
    · refine ⟨j, by simp [hj], fun k hk => ?_⟩
      rcases Finset.mem_cons.mp hk with rfl | hk
      · exact h'
      · exact map_dvd ψ.pb (h k hk)

/-- If one ratio has no limit, we can make the reciprocal holomorphic and vanishing. -/
theorem far (hx : x.Min) (hr : Normal J r) (ht : Normal J t) {f g}
    (hf : Rep r f) (hg : Rep t g)
    (h : ¬ ∃ c, Tendsto (fun s => f (x s) / g (x s)) U (𝓝 c)) :
    ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Preserves φ J J ∧
      ∃ k, φ.pb t = φ.pb r * k ∧ val k = 0 := by
  obtain ⟨y,φ,hd,hp,e⟩ := pair hx hr ht
  have hnot : ¬φ.pb t ∣ φ.pb r := by
    rintro ⟨u,hu⟩
    exact h ⟨_,hd.ratio hg hf (ht.on_probe hg hx) hu⟩
  obtain ⟨k,hk⟩ := e.resolve_right hnot
  exact ⟨y,φ,hd,hp,k,hk,val_factor hk fun ha => hnot ha.symm.dvd⟩

end Toric

variable {n : ℕ} {S : Type*} {U : Ultrafilter S}
  {x y : Probe U n} {J : Finset (Fin n)}

/-- The coordinates in `J` cannot be reduced by further toroidal refinement. -/
def Probe.Reduced (x : Probe U n) (J : Finset (Fin n)) : Prop :=
  ∀ ⦃y : Probe U n⦄ ⦃φ L⦄, Dom x φ y → Preserves φ J L → J.card ≤ L.card

lemma Probe.Reduced.dom (hr : x.Reduced J) {φ} (hd : Dom x φ y) (hp : Preserves φ J J) :
    y.Reduced J :=
  fun _ _ _ hd' hp' => hr (hd.trans hd') (hp.trans hp')

lemma exists_reduced (x : Probe U n) (J) :
    ∃ L, ∃ y : Probe U n, ∃ φ, Dom x φ y ∧ Preserves φ J L ∧ y.Reduced L := by
  induction h : J.card using Nat.strong_induction_on generalizing x J with
  | h m ih =>
    by_cases hr : x.Reduced J
    · exact ⟨J,x,_,Dom.id x,.id,hr⟩
    unfold Probe.Reduced at hr
    push Not at hr
    obtain ⟨y,φ,L,hd,hp,hL⟩ := hr
    obtain ⟨T,z,ψ,hd',hp',hz⟩ := ih _ (hL.trans_eq h) y L rfl
    exact ⟨T,z,_,hd.trans hd',hp.trans hp',hz⟩

/-- If the ratio of two monomials has a nonzero limit, the exponents agree. -/
theorem Probe.Reduced.eq (hr : x.Reduced J) (hx : x.Min)
    {a b} (ha : Supp J a) (hb : Supp J b) {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto (fun s => monEval a (x s) / monEval b (x s)) U (𝓝 c)) :
    a = b := by
  obtain ⟨L,hL,y,φ,hd,hp,h,h'⟩ := Toric.result hx ha hb (.refl _) (.refl _)
  apply h' (Finset.eq_of_subset_of_card_le hL (hr hd hp)).ge
  have step {a b : Exp n} {c : ℂ}
      (h : φ.pb (mon b) ∣ φ.pb (mon a)) (hc : c ≠ 0)
      (ht : Tendsto (fun s => monEval a (x s) / monEval b (x s)) U (𝓝 c)) :
      Associated (φ.pb (mon b)) (φ.pb (mon a)) := by
    obtain ⟨k,hk⟩ := h
    have e : val k = c := tendsto_nhds_unique
      (hd.ratio (rep_mon _) (rep_mon _) ((mono_mon b).on_probe (rep_mon _) hx) hk) ht
    rw [hk]
    exact associated_mul_unit _ (unit_iff.mpr (by rwa [e]))
  rcases h with h | h
  · exact step h (inv_ne_zero hc) (by simpa using ht.inv₀ hc)
  · exact (step h hc ht).symm

lemma clear_denoms {ι : Type*} [Finite ι] (v : ι → ℚ) :
    ∃ d : ℤ, (d : ℂ) ≠ 0 ∧ ∃ w : ι → ℤ, ∀ i, (w i : ℂ) = d * (v i : ℂ) := by
  obtain ⟨⟨d,hd⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  change ∀ i, ∃ a : ℤ, (algebraMap ℤ ℚ) a = d • v i at h
  choose w hw using h
  refine ⟨d, by exact_mod_cast nonZeroDivisors.ne_zero hd, w, fun i => ?_⟩
  have : (w i : ℚ) = d * v i := by simpa using hw i
  exact_mod_cast this

/-- Log independence modulo bounded quantities. -/
theorem Probe.Reduced.log_indep (hr : x.Reduced J) (hx : x.Min)
    {z : S → E n} {α : ℂ} (hz : ∀ᶠ s in U, ∀ i, x s i = Complex.exp (α * z s i))
    {v : Fin n → ℚ} (hv : ∀ i, i ∉ J → v i = 0) {c : ℝ}
    (hb : ∀ᶠ s in U, ‖∑ i, z s i * (v i : ℂ)‖ ≤ c) :
    ∀ i, v i = 0 := by
  obtain ⟨d,hd,w,hw⟩ := clear_denoms v
  let a : Exp n := fun i => (w i).toNat
  let b : Exp n := fun i => (-w i).toNat
  have ew (i) : (a i : ℂ) - b i = w i := by
    exact_mod_cast show (a i : ℤ) - b i = w i from by unfold a b; omega
  have h0 (i) (hi : i ∉ J) : w i = 0 := by simpa [hv i hi] using hw i
  have ha : Supp J a := fun i hi => by simp [a,h0 i hi]
  have hb' : Supp J b := fun i hi => by simp [b,h0 i hi]
  obtain ⟨L,-,hL⟩ := limit_in_compact (f:=fun s => ∑ i, z s i * (v i : ℂ))
    (isCompact_closedBall 0 c) (U:=U) (by simpa using hb)
  have he : a = b := by
    refine hr.eq hx ha hb' (Complex.exp_ne_zero (α * d * L)) ?_
    apply Tendsto.congr' _ (hL.const_mul (α*d)).cexp
    filter_upwards [hz] with s hs
    rw [monEval,monEval,← Finset.prod_div_distrib,Finset.mul_sum,Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub,
      ← sub_mul, ew, hw]
    congr 1
    ring
  intro i
  have h := ew i
  rw [he, sub_self, hw] at h
  exact_mod_cast (mul_eq_zero.mp h.symm).resolve_left hd

lemma shrink_probe (hx : x.Min) (hr : x.Reduced J) {c : ℂ} (hc : c ≠ 0) :
    ∃ y : Probe U n, y.Min ∧ y.Reduced J ∧ ∀ s, c • y s = x s := by
  let L : E n ≃L[ℂ] E n := Units.mk0 c hc • ContinuousLinearEquiv.refl _ _
  have hp : Preserves (linear L) J J := by
    refine preserves fun i hi => ?_
    have e : (linear L).pb (coord i) = K c * coord i :=
      ((Rep.coordinate _).pb _).unique ((Rep.const _).mul (Rep.coordinate _))
    rw [e]
    exact (Normal.unit (unit_iff.mpr (by simpa))).mul (Normal.coordinate hi)
  exact ⟨_,hx.dom (dom_linear L x),hr.dom (dom_linear L x) hp,fun _ => L.apply_symm_apply _⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch
