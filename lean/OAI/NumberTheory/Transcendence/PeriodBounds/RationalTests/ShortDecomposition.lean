module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorCost
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Envelope

/-!
## Extracting short decompositions

* Root rules.
  Adapting `Schanuel.ThermalPrice.Envelope`
  (here uniform across arbitrary places of number fields).
* Main trick: `Cuts`, trading off cold cost and approximation.
  Sweeping the tradeoff threshold on a finite grid gives
  short decompositions!

See in particular the prior `PowerGrowth.split` in `Schanuel.ThermalPrice.GeometricMean`
for that tradeoff in a closely related situation.
We'll exploit that lemma and its nonarchimedean analogue.

(In `Glass` the comment that we'd use the generic shuffle
lemma with caps has thus been superseded.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

variable [NumberField K]
variable {B : ConicProfile K} {v : Place K} {t w : ℝ}
variable {L : Layout Plane X} {N : Layout Plane Y}
open Filter Topology

section
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

section Roots

variable (B v t w L N)

lemma cap_mul (x y) :
    cap B v t (L.prod N) (tmul x y) = cap B v t L x * cap B v t N y := by
  unfold cap
  rw [cold_mul, F_mul, Real.mul_rpow (F_nn ..) (F_nn ..), mul_mul_mul_comm]

lemma cap_nn (x) : 0 ≤ cap B v t L x :=
  mul_nonneg (B.nn ..) (Real.rpow_nonneg (F_nn ..) _)

lemma cap_zero : cap B v t L 0 = 0 := by simp [cap, B.zero]

omit [Nonempty X] in
lemma cost_single (x) : cap B v t L x ^ w⁻¹ ∈ costs B v t w L x :=
  ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩

lemma cost_nn (x) : 0 ∈ lowerBounds (costs B v t w L x) := by
  rintro _ ⟨I,_,z,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cap_nn ..) _

lemma root_glb (x) : IsGLB (costs B v t w L x) (root B v t w L x) :=
  isGLB_csInf ⟨_, cost_single ..⟩ ⟨_, cost_nn ..⟩

lemma root_nn (x) : 0 ≤ root B v t w L x := (root_glb ..).2 (cost_nn ..)

lemma root_zero : root B v t w L 0 = 0 :=
  le_antisymm ((root_glb ..).1 ⟨Empty,inferInstance,0,by simp,by simp⟩) (root_nn ..)

lemma root_add (x y) :
    root B v t w L (x+y) ≤ root B v t w L x + root B v t w L y := by
  apply ((root_glb ..).add (root_glb ..)).2
  rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  exact (root_glb ..).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩

lemma root_sum (s : Finset I) (x : I → X → K) :
    root B v t w L (∑ i ∈ s, x i) ≤ ∑ i ∈ s, root B v t w L (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [root_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (root_add ..).trans (add_le_add le_rfl ih)

lemma root_mul (x y) :
    root B v t w (L.prod N) (tmul x y) ≤
      root B v t w L x * root B v t w N y := by
  apply ((root_glb ..).mul_right (root_nn ..)).2
  rintro _ ⟨a,ha,rfl⟩
  apply ((root_glb ..).mul_left (cost_nn _ _ _ _ _ _ ha)).2
  rcases ha with ⟨I,_,z,rfl,rfl⟩
  rintro _ ⟨_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  refine (root_glb ..).1 ⟨I × J,inferInstance,fun p => tmul (z p.1) (u p.2), ?_, ?_⟩
  · ext; simp [Fintype.sum_prod_type, Finset.sum_mul_sum]
  · simp only [Fintype.sum_prod_type, cap_mul, Real.mul_rpow (cap_nn ..) (cap_nn ..),
      Finset.sum_mul_sum]

variable {L N}

lemma root_local_le (e : X ≃ Y) (h : L.Local N e) (y) :
    root B v t w L (y ∘ e) ≤ root B v t w N y := by
  apply (root_glb ..).2
  rintro _ ⟨I,_,z,rfl,rfl⟩
  refine (root_glb ..).1 ⟨I,inferInstance,fun i => z i ∘ e,by ext; simp,?_⟩
  simp only [cap, cold_equiv B e h, F_equiv]

variable {t w}

lemma low_cap (ht : 0 < t) (x : X → K) :
    F v x ^ t ≤ cap B v t L x := by
  by_cases hx : x = 0
  · simp [hx, F_zero, Real.zero_rpow ht.ne', cap_zero]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (F_nn ..) _) (cold_lower B L hx)

lemma root_lower (ht : 0 < t) (hw : t ≤ w) (x : X → K) :
    (F v x ^ t) ^ w⁻¹ ≤ root B v t w L x := by
  apply (root_glb ..).2
  rintro _ ⟨I,_,z,rfl,rfl⟩
  have wp := ht.trans_le hw
  rw [← Real.rpow_mul (F_nn ..), ← div_eq_mul_inv]
  refine (Real.rpow_le_rpow (F_nn ..) (F_sum ..) (by positivity)).trans ?_
  refine (ThermalPrice.Envelope.sub_sum (by positivity) ((div_le_one wp).mpr hw)
    (fun _ => F_nn ..) _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [div_eq_mul_inv, Real.rpow_mul (F_nn ..)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (F_nn ..) _) (low_cap _ _ ht _) (by positivity)

theorem root_rules (ht : 0 < t) (hw : t ≤ w) : RootRules B v t w where
  glb _ _ := root_glb ..
  zero _ := root_zero ..
  lower _ _ := root_lower _ _ ht hw _
  upper _ _ := (root_glb ..).1 (cost_single ..)
  mul _ _ _ _ := root_mul ..
  adds _ _ := root_sum ..
  relabel N e y := by
    have h : (N.comap e).Local N e := fun _ _ _ h => h
    refine le_antisymm (root_local_le _ _ _ _ _ h y) ?_
    simpa [Function.comp_assoc] using root_local_le B v t w _ h.symm (y ∘ e)

end Roots
end

section Grid

variable {s : Finset Plane}

section
variable [Finite X] [Nonempty X]

omit [NumberField K] in
lemma exp_cold (B : ConicProfile K) (L : Layout Plane X) {x} (hx : x ≠ 0) :
    Real.exp (B.log L x) = B.ρ L x := Real.exp_log (B.pos _ hx)

omit [NumberField K] in
lemma cold_pow (B : ConicProfile K) (L : Layout Plane X) (x n) :
    B.ρ (L.pow n) (tpow x n) = B.ρ L x ^ n := by
  simp [tpow, Layout.pow, cold_prod]

/-- Some uniform constant will do. -/
private def factor (z : Profile) (s : Finset Plane) :=
  (2 : ℝ) ^ (z.overhead s * bits (Fin 2))

omit [NumberField K] in
private lemma cold_sub (hL : L.supp ⊆ s) {x y a}
    (hx : B.ρ L x ≤ a) (hy : B.ρ L y ≤ a) :
    B.ρ L (x-y) ≤ a * factor B.z s := by
  let p := B.incl ∘ x
  let q := B.incl ∘ y
  obtain ⟨i, hi⟩ := B.z.sum hL ![p,-q]
  rw [ConicProfile.ρ, show B.incl ∘ (x-y) = p - q from funext fun _ => map_sub ..]
  rw [sub_eq_add_neg]
  rw [Fin.sum_univ_two] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  fin_cases i
  · exact hx
  · exact le_trans (by simpa using B.z.smul_le L q (-1)) (show B.z.ρ L q ≤ a from hy)
end

variable [Fintype X]

lemma F_sub (v : Place K) (x y : X → K) :
    F v (x-y) ≤ F v x + F v y := by
  cases v with
  | inf a =>
    simp only [F_inf, show a.embedding ∘ (x-y) = a.embedding ∘ x - a.embedding ∘ y from
        funext fun _ => map_sub ..]
    rw [sub_eq_add_neg]
    exact (eu_add ..).trans_eq (by rw [eu_neg])
  | fin c =>
    let := nv c
    simp only [F_fin, sub_eq_add_neg]
    exact (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_add_le ..).trans_eq (by rw [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_neg])

/-- For a given tensor, having the two-way tradeoff at a given log price.
Split any rate strictly above that price as a + b*t.
Get cold cost per copy at most a and error rate at most b. -/
def Cuts (B : ConicProfile K) (v : Place K) (t : ℝ)
    (L : Layout Plane X) (x : X → K) (p : ℝ) : Prop :=
  ∀ a b : ℝ, p < a + b*t → ∀ᶠ n : ℕ in atTop,
    ∃ z, B.ρ (L.pow n) z ≤ Real.exp (n*a) ∧ F v (tpow x n - z) ≤ Real.exp (n*b)

variable [Nonempty X]

private lemma cost_step (ht : 0 < t) (hL : L.supp ⊆ s)
    {x y z : X → K} {a b : ℝ}
    (hy : B.ρ L y ≤ Real.exp a) (hz : B.ρ L z ≤ Real.exp a)
    (hy' : F v (x-y) ≤ Real.exp b) (hz' : F v (x-z) ≤ Real.exp b) :
    cap B v t L (z-y) ≤ Real.exp (a+b*t) * (factor B.z s * 2 ^ t) := by
  have f : F v (z-y) ≤ Real.exp b * 2 := by
    rw [show z-y = x-y-(x-z) by abel, mul_two]
    exact (F_sub ..).trans (add_le_add hy' hz')
  refine (mul_le_mul (cold_sub hL hz hy) (Real.rpow_le_rpow (F_nn ..) f ht.le)
    (Real.rpow_nonneg (F_nn ..) _) (by unfold factor; positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, Real.exp_add,
    mul_mul_mul_comm]

lemma Cuts.short (ht : 0 < t) {x} (hx : x ≠ 0) {p} (h : Cuts B v t L x p) :
    Short B v t L x p := by
  intro r hr ε hε
  obtain ⟨u, hu, hur⟩ := exists_between hr
  obtain ⟨δ, hd, hdr⟩ := exists_between (sub_pos.mpr hur)
  have htoll : 0 < r-(u+δ) := by linarith only [hdr]
  let s := L.finite_supp.toFinset
  have hL : L.supp ⊆ s := by simp [s]

  obtain ⟨m, hm⟩ := exists_nat_gt ((B.log L x + 1) / δ)
  rw [div_lt_iff₀ hd] at hm
  let a (i : Fin (m+1)) := i.val * δ - 1
  let b (i) := (u - a i) / t
  have ub i : a i + b i * t = u := by rw [show b i = _ / t from rfl, div_mul_cancel₀ _ ht.ne']; ring

  have steps (i) : ∀ᶠ n : ℕ in atTop, ∃ z,
      B.ρ (L.pow n) z ≤ Real.exp (n*a i) ∧ F v (tpow x n - z) ≤ Real.exp (n*b i) ∧
      (i = Fin.last m → z = tpow x n) := by
    by_cases hi : i = Fin.last m
    · subst i
      have hi : B.log L x ≤ a (Fin.last m) := by
        simpa only [a, Fin.val_last] using (le_sub_iff_add_le.mpr hm.le)
      refine Eventually.of_forall fun n => ⟨tpow x n, ?_, by simp [F_zero, (Real.exp_pos _).le],
        fun _ => rfl⟩
      rw [cold_pow, ← exp_cold B L hx, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (by positivity))
    · filter_upwards [h (a i) (b i) (by rwa [ub])] with n hn
      obtain ⟨z,hz,hz'⟩ := hn
      exact ⟨z,hz,hz',fun e => (hi e).elim⟩

  have grows {d : ℝ} (hd : 0 < d) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ Real.exp (n*d) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)).eventually
      (eventually_ge_atTop C)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr steps, grows hε m,
    grows htoll (factor B.z s * 2 ^ t)] with n hn steps' hc he
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  choose z hz hz' hzlast using steps'
  have hz0 : z 0 = 0 := by
    by_contra ne
    refine not_lt_of_ge ((cold_lower _ _ ne).trans (hz 0)) (Real.exp_lt_one_iff.mpr ?_)
    exact mul_neg_of_pos_of_neg np (by simp [a])
  refine ⟨Fin m, inferInstance, fun i => z i.succ - z i.castSucc, by simpa using hc, ?_, ?_⟩
  · intro i
    have step : a i.succ = a i.castSucc + δ := by simp [a]; ring
    have h₁ : a i.castSucc ≤ a i.succ := by rw [step]; exact le_add_of_nonneg_right hd.le
    have h₂ : b i.succ ≤ b i.castSucc :=
      div_le_div_of_nonneg_right (sub_le_sub_left h₁ _) ht.le
    have hilift {a b : ℝ} (hab : a ≤ b) : Real.exp (n*a) ≤ Real.exp (n*b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab np.le)
    refine (cost_step ht ((L.supp_pow n).trans hL)
      ((hz _).trans (hilift h₁)) (hz _) (hz' _) ((hz' _).trans (hilift h₂))).trans ?_
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, step, ← ub i.castSucc]
    congr 1
    ring
  · have e := (Fin.sum_univ_succ z).symm.trans (Fin.sum_univ_castSucc z)
    rw [hz0, zero_add, hzlast _ rfl] at e
    rw [Finset.sum_sub_distrib, e, add_sub_cancel_left]

end Grid

section Rates
open OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost (width_nonneg)

variable {q : Slip K}

lemma span_pos (ht : 0 < t) (s : Finset Plane) : 0 < width s + t :=
  add_pos_of_nonneg_of_pos (width_nonneg s) ht

lemma Quote.strict [Finite X] [Nonempty X] (h : Quote B v t q) (ht : 0 < t)
    (L : Layout Plane X) {x} (hx : x ≠ 0) : 0 < q.ρ L x :=
  h.pos ht (Set.subset_univ _) hx

lemma Quote.pow [Finite X] [Nonempty X] (h : Quote B v t q) (L : Layout Plane X) (x n) :
    q.ρ (L.pow n) (tpow x n) = q.ρ L x ^ n :=
  h.toPrinciples.pow L (Set.subset_univ _) x n

variable [Fintype X] [Nonempty X]
variable {x : X → K} {n : ℕ} {s : Finset Plane}

/-- Per-copy log root. -/
def rate (B : ConicProfile K) (v : Place K) (t w : ℝ) (L : Layout Plane X) (x) (n : ℕ) :=
  Real.log (root B v t w (L.pow n) (tpow x n)) * w / n

omit [Nonempty X] in
private lemma cost_le_rate {c : ℝ} (hw : 0 < w) (hc : 0 < c) (hn : 0 < n)
    (h : (c ^ n) ^ w⁻¹ ≤ root B v t w (L.pow n) (tpow x n)) :
    Real.log c ≤ rate B v t w L x n := by
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by positivity), Real.log_pow, mul_comm (_ : ℝ) (Real.log c),
    ← div_eq_inv_mul, div_le_iff₀ hw] at hlog
  exact (le_div_iff₀ (by positivity)).mpr hlog

private lemma F_root (ht : 0 < t) (s : Finset Plane) :
    ((F v x ^ t) ^ n) ^ (width s+t)⁻¹ ≤ root B v t (width s+t) (L.pow n) (tpow x n) := by
  rw [Profile.pow_rpow_comm (F_nn ..), ← F_pow]
  exact root_lower _ _ ht (le_add_of_nonneg_left (width_nonneg _)) _

lemma F_le_rate (B : ConicProfile K) (v : Place K) (ht : 0 < t) (s : Finset Plane)
    (L : Layout Plane X) (hx : x ≠ 0) (hn : 0 < n) :
    Real.log (F v x ^ t) ≤ rate B v t (width s+t) L x n :=
  cost_le_rate (span_pos ht s) (Real.rpow_pos_of_pos (F_pos _ hx) _) hn (F_root ht s)

lemma Quote.le_root (h : Quote B v t q) (ht : 0 < t) (hL : L.supp ⊆ s) (x) :
    q.ρ L x ^ (width s+t)⁻¹ ≤ root B v t (width s+t) L x := by
  apply (root_glb ..).2
  rintro _ ⟨I,_,z,rfl,rfl⟩
  exact (h.adds s L hL z).trans (Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (h.nn ..) (h.upper ..) (inv_pos.mpr (span_pos ht s)).le)

lemma Quote.le_rate (h : Quote B v t q) (ht : 0 < t) (hL : L.supp ⊆ s)
    (hx : x ≠ 0) (hn : 0 < n) :
    Real.log (q.ρ L x) ≤ rate B v t (width s+t) L x n := by
  apply cost_le_rate (span_pos ht s) (h.strict ht _ hx) hn
  rw [← h.pow]
  exact h.le_root ht ((L.supp_pow n).trans hL) _

lemma Cut.rate (ht : 0 < t) (s : Finset Plane) (hx : x ≠ 0) (hn : 0 < n)
    {a b : ℝ}
    (h : Cut B v t (L.pow n) (tpow x n) (Real.exp (n*a)) (Real.exp (n*b))) :
    rate B v t (width s+t) L x n ≤ a * (width s+t) + b := by
  let w := width s+t
  have hw : 0 < w := span_pos ht s
  have hr : 0 < root B v t w (L.pow n) (tpow x n) := by
    have hf := F_pos v hx
    exact lt_of_lt_of_le (by positivity) (F_root ht s)
  obtain ⟨I,_,z,sz,hz,sum⟩ := h
  have h : root B v t w (L.pow n) (tpow x n) ≤
      Real.exp (n*a) * Real.exp (n*b) ^ w⁻¹ := by
    refine ((root_glb ..).1 ⟨I,inferInstance,z,sum,rfl⟩).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right sz (by positivity)))
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (cap_nn ..) (hz i) (by positivity)
  rw [← Real.exp_mul, ← Real.exp_add] at h
  apply (div_le_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hr).mpr h) hw.le).trans_eq ?_
  change _ = (a*w + b)*n
  field_simp

lemma Quote.tendsto (h : Quote B v t q) (ht : 0 < t) (hL : L.supp ⊆ s)
    (hx : x ≠ 0) (hs : Short B v t L x (Real.log (q.ρ L x))) :
    Tendsto (rate B v t (width s+t) L x) atTop (𝓝 (Real.log (q.ρ L x))) := by
  refine tendsto_order.mpr ⟨fun a ha => (eventually_gt_atTop 0).mono fun _ hn =>
    ha.trans_le (h.le_rate ht hL hx hn), fun c hc => ?_⟩
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hw := span_pos ht s
  obtain ⟨a,ha,hab⟩ := exists_between (div_pos (sub_pos.mpr hbc) hw)
  filter_upwards [eventually_gt_atTop 0, hs b hb a ha] with n hn cut
  exact (cut.rate ht s hx hn).trans_lt (lt_sub_iff_add_lt.mp ((lt_div_iff₀ hw).mp hab))

lemma Quote.le_cheap (h : Quote B v t q) (ht : 0 < t) {p}
    (hc : Cheap B v t L x p) :
    q.ρ L x ≤ Real.exp p := by
  by_cases hx : x = 0
  · rw [hx, h.zero]; positivity
  rw [← Real.log_le_iff_le_exp (h.strict ht _ hx)]
  by_contra! hp
  let s := L.finite_supp.toFinset
  have hL : L.supp ⊆ s := by simp [s]
  have hw := span_pos ht s
  obtain ⟨b,hb,hbp⟩ := exists_between hp
  obtain ⟨a,ha,hab⟩ := exists_between (div_pos (sub_pos.mpr hbp) hw)
  obtain ⟨n,cut,hn⟩ := ((hc b hb a ha).and_eventually (eventually_gt_atTop 0)).exists
  exact not_lt_of_ge ((h.le_rate ht hL hx hn).trans (cut.rate ht s hx hn))
    (lt_sub_iff_add_lt.mp ((lt_div_iff₀ hw).mp hab))

omit [Nonempty X] in
lemma Short.cheap {p} (hs : Short B v t L x p) : Cheap B v t L x p :=
  fun _ hb _ ha => (hs _ hb _ ha).frequently

-- Inline diagonalization from the short private lemma `diagonal` in
-- PeriodRelations.Adelic.SurfaceDirectionalProof to avoid dependencies.
omit [Nonempty X] in
lemma Short.diagonal {c : ℝ} (hc : 0 < c) (hs : Short B v t L x (Real.log c)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      Cut B v t (L.pow n) (tpow x n)
        (Real.exp (n * ε n)) ((c * Real.exp (ε n)) ^ n) := by
  let e (j : ℕ) : ℝ := 1 / (j+1)
  let Q (m j : ℕ) := Cut B v t (L.pow m) (tpow x m)
    (Real.exp (m * e j)) ((c * Real.exp (e j)) ^ m)
  let f m := Nat.findGreatest (Q m) m
  have a j : ∀ᶠ m in atTop, Q m j := by
    have h : 0 < e j := by unfold e; positivity
    filter_upwards [hs _ (lt_add_of_pos_right _ h) _ h] with m hm
    simpa only [Q,Real.exp_nat_mul,Real.exp_add,Real.exp_log hc] using hm
  have b : Tendsto f atTop atTop :=
    tendsto_atTop.2 fun j => ((a j).and (eventually_ge_atTop j)).mono fun _ w =>
      Nat.le_findGreatest w.2 w.1
  exact ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat.comp b,
    (a 0).mono fun m k => (show Q m (f m) from Nat.findGreatest_spec (Nat.zero_le _) k)⟩

end Rates

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
