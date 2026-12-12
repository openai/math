module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.FiniteType
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# The implicit estimate

A family version of an Eisenstein-type lemma (uniform height slopes
for series), under infinitesimal unramifiedness.
Guard-subring method. We use truncation estimates in the
form of lifting to bounded polynomials modulo a power of X.

Includes adaptations from OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Fund
(cost budget calculus) and OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth.Radius
(guard and bootstrap).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Arith Real Curves.DiskEstimates

@[expose] public section

abbrev Town := Emb qbar
abbrev Port (v : Town) := completedAt v.base

lemma averaging (v : Town) : Averaging (Port v) := by
  by_cases h : v.base = none
  · unfold Port; rw [h]; exact complex_averaging
  have := completedAt.isUltrametricDist h
  exact ultra_averaging _

lemma twin : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]

lemma port_add {v : Town} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {x y : Port v} (hx : ‖x‖ ≤ exp b) (hy : ‖y‖ ≤ exp c) :
    ‖x+y‖ ≤ exp (v.arch 1 + (b + c)) := by
  have h₁ := hx.trans (exp_le_exp.mpr (le_add_of_nonneg_right hc))
  have h₂ := hy.trans (exp_le_exp.mpr (le_add_of_nonneg_left hb))
  by_cases h : v.base = none
  · rw [show v.arch 1 = 1 by simp [Emb.arch,h], exp_add]
    apply (norm_add_le ..).trans
    apply (add_le_add h₁ h₂).trans
    rw [← two_mul]; gcongr; exact twin
  rw [show v.arch 1 = 0 by simp [Emb.arch,h], zero_add]
  have := completedAt.isUltrametricDist h
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h₁ h₂)

variable {I : Type} {v : I → Town}

/-- Allowed bills. -/
structure CircuitCosts (v : I → Town) where
  good : (I → ℝ) → Prop
  nn {a} : good a → ∀ i, 0 ≤ a i
  heat : good (fun i => (v i).arch 1)
  add {a b} : good a → good b → good (fun i => a i + b i)

variable {P : CircuitCosts v}

/-- The family is paid for. -/
def Paid (P : CircuitCosts v) (x : ∀ i, Port (v i)) :=
  ∃ a, P.good a ∧ ∀ i, ‖x i‖ ≤ exp (a i)

namespace Paid

variable {x y : ∀ i, Port (v i)}

lemma small (h : ∀ i, ‖x i‖ ≤ 1) : Paid P x :=
  ⟨_, P.heat, fun i => (h i).trans (one_le_exp_iff.mpr (P.nn P.heat i))⟩

lemma zero : Paid P (fun _ => 0) := small (by simp)
lemma one : Paid P (fun _ => 1) := small (by simp)

lemma neg (h : Paid P x) : Paid P (fun i => -x i) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => by simpa using b i⟩

lemma mul (h : Paid P x) (k : Paid P y) : Paid P (fun i => x i * y i) := by
  obtain ⟨_,hb,b⟩ := h; obtain ⟨_,hc,c⟩ := k
  refine ⟨_,P.add hb hc,fun i => ?_⟩
  rw [exp_add,norm_mul]
  exact mul_le_mul (b i) (c i) (norm_nonneg _) (exp_nonneg _)

lemma add (h : Paid P x) (k : Paid P y) : Paid P (fun i => x i + y i) := by
  obtain ⟨_,hb,b⟩ := h; obtain ⟨_,hc,c⟩ := k
  exact ⟨_,P.add P.heat (P.add hb hc),fun i =>
    port_add (P.nn hb i) (P.nn hc i) (b i) (c i)⟩

def ring (P : CircuitCosts v) : Subring (∀ i, Port (v i)) where
  carrier := {x | Paid P x}
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg
  zero_mem' := zero
  one_mem' := one

lemma pow (h : Paid P x) (n : ℕ) : Paid P (fun i => x i ^ n) :=
  (ring P).pow_mem (x := x) h n

lemma prod {J : Type} {s : Finset J} {x : J → ∀ i, Port (v i)}
    (h : ∀ j ∈ s, Paid P (x j)) :
    Paid P (fun i => ∏ j ∈ s, x j i) := by
  have : Paid P (fun i => (∏ j ∈ s, x j) i) := (ring P).prod_mem h
  simpa using this

end Paid

lemma CircuitCosts.common (P : CircuitCosts v) {J : Type} {s : Finset J}
    (Q : J → (I → ℝ) → Prop) (mono : ∀ j, Monotone (Q j))
    (h : ∀ j ∈ s, ∃ a, P.good a ∧ Q j a) :
    ∃ a, P.good a ∧ ∀ j ∈ s, Q j a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, P.heat, by simp⟩
  | @insert j s _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨a,ha,k⟩ := h.1
    obtain ⟨b,hb,l⟩ := ih h.2
    refine ⟨_, P.add ha hb, mono _ (fun i => le_add_of_nonneg_right (P.nn hb i)) k,
      fun j hj => mono _ (fun i => le_add_of_nonneg_left (P.nn ha i)) (l j hj)⟩

section

open Polynomial

lemma port_root {v : Town} {p : Polynomial (Port v)} (m : p.Monic)
    {x} (hx : p.IsRoot x) {a} (hc : ∀ n, ‖p.coeff n‖ ≤ exp a) :
    ‖x‖ ≤ exp (v.arch 1 + a) := by
  have bound n : ‖p.coeff n‖ ≤ exp a * ‖p.leadingCoeff‖ := by simpa [m.leadingCoeff] using hc n
  by_cases h : v.base = none
  · rw [show v.arch 1 = 1 by simp [Emb.arch,h], exp_add]
    exact (norm_root_le m.ne_zero hx bound).trans
      (mul_le_mul_of_nonneg_right twin (exp_nonneg _))
  rw [show v.arch 1 = 0 by simp [Emb.arch,h], zero_add]
  have := completedAt.isUltrametricDist h
  exact abv_root_le (NormedField.toAbsoluteValue _) IsUltrametricDist.isNonarchimedean_norm
    m.ne_zero hx bound

variable {R E : Type} [CommRing R] [CommRing E]

lemma Paid.poly (f : ∀ i, R[X] →+* Port (v i))
    (ha : ∀ a, Paid P (fun i => f i (C a)))
    (hx : Paid P (fun i => f i X)) (p : R[X]) : Paid P (fun i => f i p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => simp_rw [map_add]; exact h.add k
  | monomial n a =>
    simp_rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact (ha a).mul (hx.pow n)

variable [Algebra R E]

lemma Paid.integral (f : ∀ i, E →+* Port (v i))
    (hf : ∀ a : R, Paid P (fun i => f i (algebraMap R E a)))
    {x : E} (h : IsIntegral R x) : Paid P (fun i => f i x) := by
  obtain ⟨p,m,eq⟩ := h
  obtain ⟨a,ha,k⟩ := P.common (s := p.support)
    (fun n a => ∀ i, ‖f i (algebraMap R E (p.coeff n))‖ ≤ exp (a i))
    (fun n _ _ le hr i => (hr i).trans (exp_le_exp.mpr (le i))) (fun _ _ => hf _)
  refine ⟨_, P.add P.heat ha, fun i =>
    port_root (m.map ((f i).comp (algebraMap R E))) ?_ (fun n => ?_)⟩
  · rw [IsRoot,eval_map,← hom_eval₂,eq,map_zero]
  rw [coeff_map]
  by_cases hz : p.coeff n = 0
  · simp [hz,exp_nonneg]
  exact k n (mem_support_iff.mpr hz) i

lemma Paid.away (r : R) [IsLocalization.Away r E]
    (f : ∀ i, E →+* Port (v i))
    (hf : ∀ a : R, Paid P (fun i => f i (algebraMap R E a)))
    (hi : Paid P (fun i => (f i (algebraMap R E r))⁻¹))
    (x : E) : Paid P (fun i => f i x) := by
  obtain ⟨⟨a,_,n,rfl⟩,eq⟩ := IsLocalization.surj (.powers r) x
  convert (hf a).mul (hi.pow n) using 1
  funext i
  have unit : IsUnit (algebraMap R E r) := IsLocalization.Away.algebraMap_isUnit _
  change x * algebraMap R E (r ^ n) = algebraMap R E a at eq
  rw [← eq,map_mul,map_pow,map_pow,inv_pow,mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (unit.map (f i)).ne_zero),mul_one]

end

/-! ### Setting for the implicit estimate -/

open PowerSeries

variable {E : Type} [CommRing E]

/-- First-order test on nilpotents uniquely determined by a set. -/
def Detects (S : Set E) : Prop :=
  ∀ {D : Type} [CommRing D] (f g : E →+* D) (J : Ideal D), J ^ 2 = 0 →
    (∀ y, f y - g y ∈ J) →
    (∀ y ∈ S, f y = g y) →
    f = g

/-- The straightforward type of variation: moving by one monomial,
with coefficient of norm at most one. -/
def Easy (φ : ∀ i, E →+* (Port (v i))⟦X⟧) (y : E) : Prop :=
  ∃ (n : ℕ) (u : ∀ i, Port (v i)),
    (∀ i, ‖u i‖ ≤ 1) ∧
    ∀ i, φ i y = C (constantCoeff (φ i y)) + C (u i) * X ^ (n+1)

lemma Easy.const {φ : ∀ i, E →+* (Port (v i))⟦X⟧} {y}
    (h : ∀ i, φ i y = C (constantCoeff (φ i y))) : Easy φ y :=
  ⟨0,fun _ => 0,by simp, fun i => by simpa using h i⟩

end

namespace Shuttle

open PowerSeries

variable {I E : Type} {v : I → Town}

section

variable {v : Town} {f g : (Port v)⟦X⟧} {b c d : ℝ} {n : ℕ}

def Limit (d : ℝ) (n : ℕ) (f : (Port v)⟦X⟧) (b : ℝ) : Prop :=
  ∃ p : Polynomial (Port v), X ^ n ∣ (f - p.toPowerSeries) ∧
    ∀ t, ‖t‖ < exp (-d) → ‖p.eval t‖ ≤ exp b

lemma Limit.mono (h : Limit d n f b) (le : b ≤ c) : Limit d n f c := by
  obtain ⟨p,e,h⟩ := h
  exact ⟨p,e,fun t ht => (h t ht).trans (exp_le_exp.mpr le)⟩

lemma Limit.nil : Limit d 0 f b :=
  ⟨0,by simp,by simp [exp_nonneg]⟩

lemma Limit.const {x : Port v} (h : ‖x‖ ≤ exp b) : Limit d n (C x) b :=
  ⟨Polynomial.C x,by simp,fun _ _ => by simpa⟩

lemma Limit.neg (h : Limit d n f b) : Limit d n (-f) b := by
  obtain ⟨p,e,h⟩ := h
  refine ⟨-p,?_, fun t ht => by simpa using h t ht⟩
  rwa [Polynomial.coe_neg, ← neg_sub' f,dvd_neg]

lemma Limit.add (h : Limit d n f b) (k : Limit d n g c)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : Limit d n (f + g) (v.arch 1 + (b + c)) := by
  obtain ⟨p,e,h⟩ := h
  obtain ⟨q,i,k⟩ := k
  refine ⟨p+q,?_, fun t ht => ?_⟩
  · rw [Polynomial.coe_add,add_sub_add_comm]
    exact dvd_add e i
  rw [Polynomial.eval_add]
  exact port_add hb hc (h t ht) (k t ht)

lemma Limit.mul (h : Limit d n f b) (k : Limit d n g c) :
    Limit d n (f * g) (b + c) := by
  obtain ⟨p,e,h⟩ := h
  obtain ⟨q,i,k⟩ := k
  refine ⟨p*q,?_, fun t ht => ?_⟩
  · rw [Polynomial.coe_mul,← sub_add_sub_cancel (f*g) (p.toPowerSeries*g), ← sub_mul, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_right i _)
  rw [Polynomial.eval_mul,norm_mul,exp_add]
  exact mul_le_mul (h t ht) (k t ht) (norm_nonneg _) (exp_nonneg _)

lemma Limit.step (h : Limit d n f d) : Limit d (n+1) (X * f) 0 := by
  obtain ⟨p,e,h⟩ := h
  refine ⟨Polynomial.X * p,?_, fun t ht => ?_⟩
  · rw [Polynomial.coe_mul, Polynomial.coe_X, pow_succ', ← mul_sub]
    exact mul_dvd_mul_left _ e
  rw [Polynomial.eval_mul, Polynomial.eval_X,norm_mul]
  exact (mul_le_mul ht.le (h t ht) (norm_nonneg _) (exp_nonneg _)).trans
    (by rw [← exp_add,neg_add_cancel])

lemma Limit.X (hd : 0 ≤ d) : Limit (v := v) d n X 0 :=
  ⟨Polynomial.X,by simp, fun _ h => by
    rw [Polynomial.eval_X]
    exact h.le.trans (exp_le_exp.mpr (neg_nonpos.mpr hd))⟩

lemma Limit.coeff {n} (h : Limit d (n+1) f b) :
    ‖coeff n f‖ ≤ exp (b + d*n) := by
  obtain ⟨p,e,h⟩ := h
  have eq := X_pow_dvd_iff.mp e n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero, Polynomial.coeff_coe] at eq
  rw [eq, exp_add, mul_comm d _,exp_nat_mul]
  have := norm_coeff_mul_pow_le (averaging v) p (exp_pos _) h n
  rwa [exp_neg,inv_pow,← div_eq_mul_inv,(div_le_iff₀ (by positivity))] at this

end

abbrev Warp (v : I → Town) := ∀ i, (Port (v i))⟦X⟧

def rod : Warp v := fun _ => X

variable (P : CircuitCosts v) (s : Finset E) (z : E → Warp v)

def Tested (i : I) (d : ℝ) (n : ℕ) :=
  ∀ y ∈ s, Limit d n (z y i) 0

def Check (w : Warp v) (a : I → ℝ) :=
  ∀ i d n, 0 ≤ d → Tested s z i d n → Limit d n (w i) (a i)

/-- Guard subring for the bootstrap. -/
def hand : Subring (Warp v) where
  carrier := {w | ∃ a, P.good a ∧ Check s z w a}
  add_mem' := by
    rintro _ _ ⟨_,ha,a⟩ ⟨_,hb,b⟩
    exact ⟨_, P.add P.heat (P.add ha hb), fun i d n hd t =>
      (a i d n hd t).add (b i d n hd t) (P.nn ha i) (P.nn hb i)⟩
  mul_mem' := by
    rintro _ _ ⟨_,ha,a⟩ ⟨_,hb,b⟩
    exact ⟨_, P.add ha hb, fun i d n hd t => (a i d n hd t).mul (b i d n hd t)⟩
  neg_mem' := by
    rintro _ ⟨_,ha,a⟩
    exact ⟨_, ha, fun i d n hd t => (a i d n hd t).neg⟩
  zero_mem' := ⟨_, P.heat, fun i d n _ _ => by
    rw [Pi.zero_apply, ← map_zero (C (R := Port (v i)))]
    exact .const (by simp [exp_nonneg])⟩
  one_mem' := ⟨_, P.heat, fun i d n _ _ => by
    rw [Pi.one_apply, ← map_one (C (R := Port (v i)))]
    exact .const (by simpa using P.nn P.heat i)⟩

lemma rod_mem : rod ∈ hand P s z :=
  ⟨_,P.heat, fun i _ _ hd _ => (Limit.X hd).mono (P.nn P.heat i)⟩

lemma source_mem {y} (hy : y ∈ s) : z y ∈ hand P s z :=
  ⟨_,P.heat, fun i _ _ _ t => (t y hy).mono (P.nn P.heat i)⟩

lemma const_mem {x} (h : Paid P x) : (fun i => C (x i)) ∈ hand P s z := by
  obtain ⟨_,ha,a⟩ := h
  exact ⟨_,ha, fun i _ _ _ _ => .const (a i)⟩

lemma bootstrap (h : ∀ y ∈ s, ∃ w ∈ hand P s z, z y = rod * w) :
    ∃ d, P.good d ∧ ∀ i n, Tested s z i (d i) n := by
  obtain ⟨d,hd,k⟩ := P.common (s := s)
    (fun y a => ∃ w, z y = rod * w ∧ Check s z w a)
    (by
      rintro y _ _ le ⟨w,g,q⟩
      exact ⟨w,g,fun i d n hd t => (q i d n hd t).mono (le i)⟩)
    (fun y hy => by
      obtain ⟨w,⟨a,ha,q⟩,g⟩ := h y hy
      exact ⟨a,ha,w,g,q⟩)
  refine ⟨d,hd, fun i n => ?_⟩
  induction n with
  | zero => exact fun _ _ => .nil
  | succ n ih =>
    intro y hy
    obtain ⟨w,g,q⟩ := k y hy
    rw [g]
    exact (q i _ n (P.nn hd i) ih).step

variable [CommRing E]

variable [Algebra ℚ E]

lemma ext_s {D : Type} [CommRing D] (hs : Algebra.adjoin ℚ (s : Set E) = ⊤)
    (f g : E →+* D) (e : ∀ y ∈ s, f y = g y) (y) : f y = g y := by
  apply Algebra.adjoin_induction (p := fun y _ => f y = g y) (s := (s : Set E)) (R := ℚ)
  · exact e
  · exact DFunLike.congr_fun (show f.comp (algebraMap ℚ E) = g.comp (algebraMap ℚ E)
      from Subsingleton.elim _ _)
  · intros; simp [*]
  · intros; simp [*]
  simp [hs]

lemma step2 {D : Type} [CommRing D] (hs : Algebra.adjoin ℚ (s : Set E) = ⊤)
    {S : Set E} (det : Detects S) (f g : E →+* D) (t : D)
    (e : ∀ y ∈ s, t ∣ f y - g y)
    (k : ∀ y ∈ S, t ^ 2 ∣ f y - g y) (y) :
    t ^ 2 ∣ f y - g y := by
  let J := Ideal.span {t}
  let q := Ideal.Quotient.mk (J ^ 2)
  have once (y) : f y - g y ∈ J :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (ext_s s hs ((Ideal.Quotient.mk J).comp f)
      ((Ideal.Quotient.mk J).comp g) (fun y hy =>
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr (e y hy))) y)
  have test (y) : t ^ 2 ∣ f y - g y ↔ (q.comp f) y = (q.comp g) y := by
    rw [RingHom.comp_apply,RingHom.comp_apply]
    unfold q J
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  apply (test y).mpr
  refine DFunLike.congr_fun (det _ _ (J.map q) ?_ ?_ (fun y hy => (test y).mp (k y hy))) y
  · rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  intro y; rw [RingHom.comp_apply,RingHom.comp_apply,← map_sub]
  exact Ideal.mem_map_of_mem q (once y)

lemma weft (hs : Algebra.adjoin ℚ (s : Set E) = ⊤)
    {S : Set E} (det : Detects S)
    (f g : E →+* Warp v)
    (diff : ∀ y, f y - g y = rod * z y)
    (gmem : ∀ y, g y ∈ hand P s z)
    (easy : ∀ y ∈ S, ∃ w ∈ hand P s z, f y - g y = rod ^ 2 * w) :
    ∃ d, P.good d ∧ ∀ y, ∃ a, P.good a ∧
      ∀ i n, ‖coeff n (f y i)‖ ≤ exp (a i + d i * n) := by
  let H := hand P s z
  have fmem (y) : f y ∈ H := by
    apply Algebra.adjoin_induction (p := fun y _ => f y ∈ H) (s := (s : Set E)) (R := ℚ)
    · intro y hy
      rw [← sub_add_cancel (f y) (g y), diff]
      exact H.add_mem (H.mul_mem (rod_mem ..) (source_mem P s z hy)) (gmem y)
    · intro q
      have eq : f.comp (algebraMap ℚ E) = g.comp (algebraMap ℚ E) := Subsingleton.elim _ _
      rw [← RingHom.comp_apply,eq]
      exact gmem _
    · intros; rw [map_add]; exact H.add_mem ‹_› ‹_›
    · intros; rw [map_mul]; exact H.mul_mem ‹_› ‹_›
    simp [hs]
  have gap y : ∃ w ∈ H, z y = rod * w := by
    let t : H := ⟨rod,rod_mem ..⟩
    obtain ⟨w,hw⟩ := step2 s hs det (f.codRestrict H fmem) (g.codRestrict H gmem) t
      (fun y hy => ⟨⟨z y,source_mem P s z hy⟩, Subtype.ext (diff y)⟩)
      (fun y hy => by
        obtain ⟨w,m,e⟩ := easy y hy
        exact ⟨⟨w,m⟩,Subtype.ext e⟩) y
    have eq : f y - g y = rod ^ 2 * w.val := congrArg Subtype.val hw
    rw [diff,sq,mul_assoc] at eq
    exact ⟨_,w.property,funext fun i => X_mul_injective (congrFun eq i)⟩
  obtain ⟨d,hd,test⟩ := bootstrap P s z fun y _ => gap y
  refine ⟨d,hd,fun y => ?_⟩
  obtain ⟨a,ha,k⟩ := fmem y
  exact ⟨a,ha,fun i n => (k i _ _ (P.nn hd i) (test i _)).coeff⟩

/-- The implicit estimate. One slope `d` from the cost class
for all coefficients, and a paid offset depending on the element. -/
public theorem implicit_slope [Algebra.FiniteType ℚ E]
    (φ : ∀ i, E →+* (Port (v i))⟦X⟧)
    (paid : ∀ y, Paid P (fun i => constantCoeff (φ i y)))
    (det : Detects {y | Easy φ y}) :
    ∃ d, P.good d ∧ ∀ y, ∃ a, P.good a ∧
      ∀ i n, ‖coeff n (φ i y)‖ ≤ exp (a i + d i * n) := by
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := ℚ) (A := E)
  let f : E →+* Warp v := RingHom.pi fun i =>
    (expand 2 (by decide)).toRingHom.comp (φ i)
  let g : E →+* Warp v := RingHom.pi fun i => C.comp (constantCoeff.comp (φ i))
  have gap y i : X ∣ f y i - g y i := by
    rw [X_dvd_iff,map_sub,sub_eq_zero]
    simp [f,g]
  choose w hw using gap
  have easy (y : E) (h : Easy φ y) :
      ∃ u ∈ hand P t w, f y - g y = rod ^ 2 * u := by
    obtain ⟨n,u,m,e⟩ := h
    refine ⟨_, (hand P t w).mul_mem
      (const_mem P t w (Paid.small m))
      ((hand P t w).pow_mem (rod_mem ..) (2*n)), ?_⟩
    funext i
    change expand 2 (by decide) (φ i y) - C (constantCoeff (φ i y)) =
        X ^ 2 * (C (u i) * X ^ (2*n))
    nth_rw 1 [e]
    rw [map_add,map_mul,map_pow,expand_X,expand_C,expand_C,pow_mul]
    ring
  obtain ⟨d,hd,k⟩ := weft P t w ht det f g (fun y => funext (hw y))
    (fun y => const_mem P t w (paid y)) easy
  refine ⟨_,P.add hd hd, fun y => ?_⟩
  obtain ⟨a,ha,r⟩ := k y
  refine ⟨a,ha,fun i n => ?_⟩
  rw [← coeff_expand_mul 2 (by decide)]
  rw [show (d i + d i) * (n : ℝ) = d i * ((2*n : ℕ) : ℝ) by push_cast; ring]
  exact r i (2*n)

end Shuttle
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
