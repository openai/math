module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ArchimedeanBound
import OAI.NumberTheory.Transcendence.Arith.Place.Approx

/-!
# The finite-place obstruction from tensor powers

HasUniformTriangleBound approximation gives a splitting with the prescribed finite-place
bounds. After choosing a tensor power large enough to control the
rates, split the powers at a weight threshold and use the Archimedean
bound to derive the finite-place obstruction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

variable [NumberField K] {S : Finset (FinPlace K)}

namespace FinitePlaceNormBound
variable {w : FinPlace K} {x y : X → K} {a b : ℝ}

lemma zero : FinitePlaceNormBound w (0 : X → K) a := by
  intro i; rw [Pi.zero_apply,map_zero]; positivity

lemma mono (h : FinitePlaceNormBound w x a) (hab : a ≤ b) : FinitePlaceNormBound w x b :=
  fun i => (h i).trans (Real.exp_le_exp.mpr hab)

lemma add (h : FinitePlaceNormBound w x a) (h' : FinitePlaceNormBound w y a) : FinitePlaceNormBound w (x+y) a :=
  fun i => (w.isNonarchimedean _ _).trans (max_le (h i) (h' i))

lemma neg (h : FinitePlaceNormBound w x a) : FinitePlaceNormBound w (-x) a := by
  intro i
  simpa using h i

lemma sub (h : FinitePlaceNormBound w x a) (h' : FinitePlaceNormBound w y a) : FinitePlaceNormBound w (x-y) a := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma sum [Fintype I] {x : I → X → K} (h : ∀ i, FinitePlaceNormBound w (x i) a) :
    FinitePlaceNormBound w (∑ i, x i) a :=
  Finset.sum_induction _ (fun z => FinitePlaceNormBound w z a) (fun _ _ => add) zero (fun i _ => h i)

lemma prod [Fintype I] {x : I → X → K} {a : I → ℝ} (h : ∀ i, FinitePlaceNormBound w (x i) (a i)) :
    FinitePlaceNormBound w (tpi x) (∑ i, a i) := by
  intro f
  rw [tpi, map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => h _ _)

lemma integral_iff : (∀ i, IsIntegral ℤ (x i)) ↔ ∀ w, FinitePlaceNormBound w x 0 := by
  simp only [FinitePlaceNormBound,Real.exp_zero,FinPlace.isIntegral_iff]
  exact forall_comm

lemma int (h : ∀ i, IsIntegral ℤ (x i)) : FinitePlaceNormBound w x 0 := integral_iff.mp h w

end FinitePlaceNormBound

lemma stencil [Finite X] (w : FinPlace K) (x : X → K) {r : FinPlace K → ℝ}
    (hr : ∀ᶠ u in cofinite, r u = 0) :
    ∃ c : K, ∀ u, FinitePlaceNormBound u ((if u = w then x else 0) - c • x) (r u) := by
  let D (u : FinPlace K) := max 1 (u.place.abvMax x)
  let R u := Real.exp (r u) / D u
  have pos u : 0 < D u := zero_lt_one.trans_le (le_max_left ..)
  have rp u : 0 < R u := div_pos (Real.exp_pos _) (pos _)
  have he : ∀ᶠ u in cofinite, 1 ≤ R u := by
    filter_upwards [hr,Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range x))] with u hu hu'
    unfold R D
    rw [hu,Real.exp_zero,max_eq_left hu',div_one]
  obtain ⟨c,hc,hc'⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun u _ => rp u) rp he
  have bound (u : FinPlace K) (t : K) (ht : u.abv t ≤ R u) : FinitePlaceNormBound u (-(t • x)) (r u) := by
    refine FinitePlaceNormBound.neg (fun i => ?_)
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    have hx := u.place.le_abvMax (Set.finite_range x) i
    exact (mul_le_mul_of_nonneg_left (hx.trans (le_max_right ..)) (u.abv.nonneg _)).trans
      ((le_div_iff₀ (pos _)).mp ht)
  refine ⟨c,fun u => ?_⟩
  split
  · next h => simpa [sub_smul] using bound u _ (hc u h).le
  · next h => simpa using bound u _ (hc' u h)

lemma glue [Finite X] [Nonempty X] (hL : L.supp ⊆ s)
    {x : X → K} (hx : ∀ i, IsIntegral ℤ (x i)) {b : S → ℝ} (hb : ∀ w, b w ≤ 0)
    {n : ℝ}
    (split : ∀ w, ∃ y, FinitePlaceNormBound w.val (x - y) (b w) ∧ cold v L y ≤ Real.exp n) :
    ∃ y, (∀ i, IsIntegral ℤ (y i)) ∧ (∀ w, FinitePlaceNormBound w.val (x - y) (b w)) ∧
      cold v L y ≤ Real.exp (n + v.overhead s * Real.log S.card) := by
  choose y hy cheap using split
  let r u := if h : u ∈ S then b ⟨u,h⟩ else 0
  have hr : ∀ᶠ u in cofinite, r u = 0 :=
    mem_cofinite.mpr (S.finite_toSet.subset fun u h =>
      by_contradiction fun hu => h (dite_eq_right hu))
  choose c hc using fun w => stencil w.val (y w) hr
  let z := ∑ w, c w • y w
  have bill u : FinitePlaceNormBound u (x-z) (r u) := by
    let t := ∑ w : S, if u = w.val then y w else 0
    have a := FinitePlaceNormBound.sum (fun w => hc w u)
    rw [Finset.sum_sub_distrib] at a
    have q : FinitePlaceNormBound u (x-t) (r u) := by
      unfold r
      split
      · next h =>
        have ht : t = y ⟨u,h⟩ := by
          unfold t
          rw [Finset.sum_eq_single_of_mem ⟨u,h⟩ (Finset.mem_univ _)
            (fun w _ ne => ite_eq_right (fun eq => ne (Subtype.ext eq.symm))), ite_eq_left rfl]
        rw [ht]; exact hy ⟨_,h⟩
      · next h =>
        rw [show t = 0 from Finset.sum_eq_zero (fun w _ =>
          ite_eq_right (by rintro rfl; exact h w.property)), sub_zero]
        exact .int hx
    simpa using q.add (show FinitePlaceNormBound u (t-z) (r u) from a)
  refine ⟨z, FinitePlaceNormBound.integral_iff.mpr (fun u => ?_),fun w =>
    (bill w).mono (by simp [r]),?_⟩
  · rw [← sub_sub_cancel x z]
    exact FinitePlaceNormBound.sub (.int hx) ((bill u).mono (by unfold r; split; exact hb _; exact le_rfl))
  · rw [← Fintype.card_coe]
    exact cold_merge hL (fun w => (cold_smul ..).trans (cheap w))

variable [Fintype X] [Nonempty X]

omit [NumberField K] in
lemma cold_pow {x : X → K} {m : ℝ} (hx : cold v L x = Real.exp m) (k : ℕ) :
    cold v (L.pow k) (tpow x k) = Real.exp (k*m) := by
  rw [Layout.pow,tpow,cold_prod,Real.exp_nat_mul]
  simp [hx]

variable [Gauge.ScalarCover.{0}]

lemma amplify [Fintype I] [Nonempty I] (hv : Seed v)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {x : X → K} {a m : ℝ}
    (ha : ArchimedeanNormBound x a) (hx : cold v L x = Real.exp m)
    {c : ℝ} (hc : 0 ≤ c)
    {slope : S → ℝ} (hn : ∀ w, 0 ≤ slope w)
    (r : I → ℝ)
    (y : I → X → K) (hy : ∑ i, y i = x) (hi : ∀ i j, IsIntegral ℤ (y i j))
    (cheap : ∀ i, cold v L (y i) ≤
      Real.exp ((m - 1 - v.overhead s * Real.log (Fintype.card I)) + c*r i))
    {b : S → ℝ} (bill : ∀ i w, FinitePlaceNormBound w.val (y i) (b w - slope w * r i)) :
    0 ≤ a + weightedSum b := by
  let j := Real.log (Fintype.card I)
  let n := m - 1 - v.overhead s * j
  obtain ⟨d,hd⟩ : ∃ d, ∀ i, ArchimedeanNormBound (y i) d := by
    choose D h using fun i => arch_exists (y i)
    obtain ⟨i,maxi⟩ := Finite.exists_max D
    exact ⟨D i, fun j => (h j).mono (maxi j)⟩
  refine add_weightedSum_nonneg_of_splittings hv hs (show (0 : ℝ) < 1 from zero_lt_one) (d := j+d) fun k => ?_
  have hP := (L.supp_pow k).trans hL
  have size : Real.log (Fintype.card (Fin k → I)) = k*j := by
    simp [j, Real.log_pow]
  let R (f : Fin k → I) := ∑ l, r (f l)
  let z (f : Fin k → I) := tpi (fun l => y (f l))
  let cool f := if R f ≤ 0 then z f else 0
  let warm f := if R f ≤ 0 then 0 else z f
  have split : tpow x k - ∑ f, cool f = ∑ f, warm f := by
    rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
    calc
      _ = ∑ f, z f := by
        rw [← hy]
        ext; simp [z,Fintype.prod_sum]
      _ = _ := Finset.sum_congr rfl fun f _ => by unfold warm cool; split <;> simp
  refine ⟨_, inferInstance, inferInstance, L.pow k, tpow x k, ∑ f, cool f, k*m,
    hP, cold_pow hx k, ha.pow k, ?_, ?_, ?_, ?_⟩
  · refine (cold_merge hP (a := k*n) (fun f => ?_)).trans (le_of_eq ?_)
    · unfold cool
      split
      · next h =>
        unfold z
        rw [Layout.pow,cold_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ => cold_nn ..)
          (fun l _ => cheap (f l))).trans ?_
        rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_add_distrib,← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact add_le_of_nonpos_right (a := k*n) (mul_nonpos_of_nonneg_of_nonpos hc h)
      · rw [cold_zero]; positivity
    · rw [size]; congr 1; dsimp only [n]; ring
  · rw [mul_add, ← size]
    refine ArchimedeanNormBound.sum (fun f => ?_)
    unfold cool
    split
    · simpa using ArchimedeanNormBound.prod (fun l => hd (f l))
    · exact arch_zero _
  · rw [split]
    intro g
    rw [Finset.sum_apply]
    refine IsIntegral.sum _ (fun f _ => ?_)
    unfold warm
    split
    · exact isIntegral_zero
    · exact IsIntegral.prod _ (fun _ _ => hi _ _)
  · rw [split]
    refine fun w => FinitePlaceNormBound.sum fun f => ?_
    unfold warm
    split
    · exact .zero
    · next h =>
      refine (FinitePlaceNormBound.prod (fun l => bill (f l) w)).mono ?_
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      simpa using sub_le_self (k*b w) (mul_nonneg (hn w) (not_le.mp h).le)

def AdmitsTensorPowerSplitting (v : Profile) (L : Layout Plane X) (x : X → K)
    (w : FinPlace K) (rate δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ y, FinitePlaceNormBound w (tpow x n - y) (n * rate) ∧
    cold v (L.pow n) y ≤ Real.exp (n * (frost v L x - δ))

theorem add_weightedSum_nonneg_of_tensorPowerSplitting (hv : Seed v) (L : Layout Plane X) (x : X → K) (hx : NonzeroIntegral x)
    {a : ℝ} (ha : ArchimedeanNormBound x a) {b : S → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (split : ∀ w, AdmitsTensorPowerSplitting v L x w.val (b w) δ) :
    0 ≤ a + weightedSum b := by
  have st n : NonzeroIntegral (tpow x n) := sturdy_prod (fun _ => hx)
  wlog neg : ∀ w, b w ≤ 0 generalizing b
  · refine le_trans (this (b := fun w => min (b w) 0) ?_ (fun _ => min_le_right ..))
      (add_le_add le_rfl (weightedSum_mono (fun _ => min_le_left ..)))
    intro w
    rcases le_total (b w) 0 with h | h
    · rw [min_eq_left h]; exact split w
    rw [min_eq_right h]
    refine Eventually.of_forall (fun n => ⟨0, ?_, ?_⟩)
    · rw [sub_zero,mul_zero]; exact .int (st n).int
    · rw [cold_zero]; positivity
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  let W := v.overhead s * Real.log 2
  let E := v.overhead s * Real.log S.card
  suffices H : ∀ α : ℝ, 0 < α → 0 ≤ a + (1-α)*weightedSum b by
    have cont : Continuous (fun α : ℝ => a + (1-α)*weightedSum b) := by fun_prop
    simpa using ge_of_tendsto
      (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall H)
  intro α hα
  obtain ⟨c,hc⟩ := exists_gt (max 0 ((W + 1 + W) / α))
  rw [max_lt_iff, div_lt_iff₀ hα] at hc
  obtain ⟨n,hn,large,localSplits⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually
      (eventually_gt_atTop (E + max 0 (1 + W - c*(α-1))))).and
      (eventually_all.mpr split))).exists
  rw [add_comm, ← lt_sub_iff_add_lt, max_lt_iff] at large
  have hP := (L.supp_pow n).trans hL
  obtain ⟨y,yi,hbill,cheap⟩ := glue hP (st n).int
    (fun w => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg w))
    localSplits
  let m := frost v L x
  have hp : cold v (L.pow n) (tpow x n) = Real.exp (n*m) :=
    cold_pow (exp_frost v L hx.ne).symm n
  change _ ≤ Real.exp (n*(m-δ) + E) at cheap
  have sz : cold v (L.pow n) (tpow x n - y) ≤ Real.exp (n*m + W) := by
    rw [sub_eq_add_neg]
    refine cold_plus hP hp.le ((cold_neg ..).trans (cheap.trans (Real.exp_le_exp.mpr ?_)))
    linarith only [large.1]
  suffices h : 0 ≤ n*a + weightedSum (fun w => (n*(1-α))*b w) by
    rw [weightedSum_mul, mul_assoc, ← mul_add] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine amplify hv hs hP (ha.pow n) hp hc.1.le
    (slope := fun w => -(n*b w)) (fun w => neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg w)))
    (fun i : Bool => cond i α (α-1))
    (fun i => cond i (tpow x n - y) y) (by simp) ?_ ?_ ?_
  · rintro (_|_) i
    · exact yi i
    · exact ((st n).int _).sub (yi _)
  · simp only [Fintype.card_bool,Nat.cast_ofNat]
    change ∀ _, _ ≤ Real.exp (n*m - 1 - W + _)
    rintro (_|_)
    · exact cheap.trans (Real.exp_le_exp.mpr (by
        simp only [Bool.cond_false]
        linarith only [large.2]))
    · exact sz.trans (Real.exp_le_exp.mpr (by
        simp only [Bool.cond_true]
        linarith only [hc.2]))
  · rintro (_|_) w
    · exact (FinitePlaceNormBound.int yi).mono (le_of_eq (by simp only [Bool.cond_false]; ring))
    · exact (hbill w).mono (le_of_eq (by simp only [Bool.cond_true]; ring))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
