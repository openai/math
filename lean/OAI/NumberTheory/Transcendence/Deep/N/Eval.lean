module

public import OAI.NumberTheory.Transcendence.Deep.N.Window
import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.RingTheory.Etale.Field
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Evaluation into a window

For each root branch we evaluate

* the field `Ω = PX.C p`, extending isometric evaluation at `tx₀` of
  the Gauss field `K`. The extension is canonical on all elements
  algebraic over K;
* `Ω[X]`, sending `X` (= ε) to `t`.

This file also contains estimates at the steps `Yⱼ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial
open Ultrametric

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p

namespace Window
variable (W : Window p l)

structure Opens (w : Pair p) (f : Ω →+* W.R) : Prop where
  θ (x) : W.θ (f x) = x
  norm (a : K) : ‖f (algebraMap K Ω a)‖ = ‖a‖
  X : f (PX.Xc p) = W.tx w 0

lemma exists_opens (w : Pair p) : ∃ f, W.Opens w f := by
  obtain ⟨φ,h₁,h₂,h⟩ := PX.exists_evalK W.θ W.lifts (W.tx w 0)
    (W.norm_tx ..) ((W.θ_tx ..).trans w.xzero)
  let := φ.toAlgebra
  let a : W.R →ₐ[K] Ω := { W.θ with commutes' := h }
  let i := AlgHom.id K Ω
  have := formallySmooth_charZero K Ω
  let b := Algebra.FormallySmooth.liftOfSurjective i a W.surj ⟨_, W.nil⟩
  refine ⟨b.toRingHom,⟨fun _ => Algebra.FormallySmooth.liftOfSurjective_apply i a _ _ _,
    fun x => (congrArg norm (b.commutes x)).trans (h₁ _), ?_⟩⟩
  rw [← PX.map_Xk]
  exact (b.commutes _).trans h₂

/-- Evaluation on algebraic elements (values on other elements noncanonical). -/
def φ (w : Pair p) := (W.exists_opens w).choose

lemma opens (w) : W.Opens w (W.φ w) := (W.exists_opens _).choose_spec

lemma θ_φ (w x) : W.θ (W.φ w x) = x := (W.opens w).θ x
lemma norm_φ (w a) : ‖W.φ w (algebraMap K Ω a)‖ = ‖a‖ := (W.opens w).norm a
lemma φ_X (w) : W.φ w (PX.Xc p) = W.tx w 0 := (W.opens w).X

lemma φ_restrict (w : Pair p) (f : K →+* W.R)
    (hf : ∀ a, ‖f a‖ = ‖a‖) (h : f (PX.Xk p) = W.tx w 0) (x : K) :
    f x = W.φ w (algebraMap K Ω x) :=
  DFunLike.congr_fun (PX.K_ext p
    (AddMonoidHomClass.isometry_of_norm f hf).continuous
    (AddMonoidHomClass.isometry_of_norm
      ((W.φ w).comp (algebraMap K Ω)) (W.norm_φ _)).continuous
    (h.trans (W.φ_X _).symm)) x

lemma unique {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (f g : E →+* W.R)
    (hb : ∀ x, f (algebraMap K E x) = g (algebraMap K E x))
    (he : ∀ y, W.θ (f y) = W.θ (g y)) (x) :
    f x = g x := by
  let := (g.comp (algebraMap K E)).toAlgebra
  let a : E →ₐ[K] W.R := { f with commutes' := hb }
  let b : E →ₐ[K] W.R := { g with commutes' := fun _ => rfl }
  have := Algebra.FormallyUnramified.of_isSeparable K E
  refine DFunLike.congr_fun (show a = b from
    Algebra.FormallyUnramified.ext _ ⟨_, W.nil⟩ ?_) x
  intro y
  rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub]
  exact sub_eq_zero.mpr (he y)

lemma act_φ (w : Pair p) (g : G) {x} (hx : IsAlgebraic K x) :
    W.act g (W.φ w x) = W.φ (w.turn g) (g.val x) := by
  let f := (W.act g).comp (W.φ w)
  let E := algebraicClosure K Ω
  refine W.unique (f.comp (algebraMap E Ω))
    ((W.φ (w.turn g)).comp (g.val.toAlgHom.comp E.val).toRingHom) ?_ ?_
    (⟨x,mem_algebraicClosure_iff'.mpr hx.isIntegral⟩ : E)
  · intro y
    change f (algebraMap K Ω y) = W.φ _ (g.val (algebraMap K Ω y))
    rw [g.val.commutes]
    refine W.φ_restrict _ (f.comp (algebraMap K Ω))
      (fun a => (W.norm_act ..).trans (W.norm_φ _ a)) ?_ y
    show W.act g (W.φ w _) = _
    rw [PX.map_Xk,W.φ_X,W.act_tx]
  · intro y
    change W.θ (W.act g (W.φ w y)) = W.θ (W.φ _ (g.val y))
    rw [W.θ_act,W.θ_φ,W.θ_φ]

open scoped Ultrametric.SubfieldInstances
variable {w v : Pair p} {j n : ℕ}

/-- At shallower Gauss levels evaluation remains isometric,
with the variable evaluated as prescribed. -/
lemma φ_on_Y (h : w.Near v j) :
    (∀ a ∈ w.Y j, ‖W.φ v a‖ = ‖a‖) ∧
    W.φ v (w.x j) = W.tx v j := by
  obtain ⟨f,h₁,_,h₂,h₃⟩ := Gauss.exists_lift W.lifts
    (algebraMap ℚ W.R) (W.norm_tx v j)
    (w.gy j) (w.dense j) (algebraMap _ Ω)
    (norm_algebraMap' _) (fun r => by
      rw [W.norm_rat, ← norm_algebraMap' Ω (algebraMap ℚ _ r),
          ← IsScalarTower.algebraMap_apply]; rfl)
    (Subsingleton.elim ..) ((W.θ_tx ..).trans h.1.symm)
  have he (x) : f x = W.φ v (x : Ω) := by
    refine W.unique f ((W.φ v).comp (algebraMap _ _)) ?_
      (fun y => (h₃ y).trans (W.θ_φ ..).symm) x
    intro a
    refine W.φ_restrict v (f.comp (algebraMap K _))
      (fun b => (h₁ _).trans (norm_algebraMap' _ b)) ?_ a
    rw [RingHom.comp_apply, show algebraMap K (w.Y j) (PX.Xk p) = w.xY j ^ p^j
        from Subtype.ext (w.xpow j).symm, map_pow,h₂]
    simpa using W.tx_pow v 0 j
  exact ⟨fun a ha => (congrArg norm (he ⟨a,ha⟩).symm).trans (h₁ _), (he _).symm.trans h₂⟩

lemma φ_Y_lip (h : w.Near v (j+n)) {x : Ω} (hx : x ∈ w.Y j) :
    ‖W.φ w x - W.φ v x‖ ≤ ‖x‖ * (l * (p^n : ℝ)⁻¹) := by
  obtain ⟨hw,hxw⟩ := W.φ_on_Y (w.near j)
  obtain ⟨hv,hxv⟩ := W.φ_on_Y (h.mono (Nat.le_add_right _ _))
  refine ((w.gy j).norm_sub_le (w.dense j)
    ((W.φ w).comp (algebraMap _ _)) ((W.φ v).comp (algebraMap _ _))
    (fun x => hw _ x.prop) (fun x => hv _ x.prop)
    (Subsingleton.elim ..) ⟨x,hx⟩).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change ‖W.φ w (w.x j) - W.φ v (w.x j)‖ ≤ _
  rw [hxw,hxv]
  exact W.tx_lip h

section Read
variable {A B : Type} [CommRing A] [CommRing B]

def ev (w : Pair p) (i : A →+* Ω) : A[X] →+* W.R :=
  eval₂RingHom ((W.φ w).comp i) (W.t w)

lemma ev_C (w) (i : A →+* Ω) (x) : W.ev w i (C x) = W.φ w (i x) :=
  eval₂_C ..

lemma ev_X (w) (i : A →+* Ω) : W.ev w i X = W.t w :=
  eval₂_X ..

lemma θ_ev (w) (i : A →+* Ω) (y) : W.θ (W.ev w i y) = i (y.coeff 0) := by
  refine DFunLike.congr_fun (show W.θ.comp (W.ev w i) = i.comp constantCoeff from ?_) y
  exact ringHom_ext (fun x => by simp [ev_C,W.θ_φ]) (by simp [ev_X,W.θ_t])

lemma ev_map (w) (f : A →+* B) (i : B →+* Ω) (y) :
    W.ev w i (y.map f) = W.ev w (i.comp f) y :=
  eval₂_map ..

lemma act_ev (w) (g : G) (i : A →+* Ω) (j : A →+* Ω)
    (h : ∀ x, IsAlgebraic K (i x)) (hj : ∀ x, g.val (i x) = j x) (y) :
    W.act g (W.ev w i y) = W.ev (w.turn g) j y := by
  refine DFunLike.congr_fun (show (W.act g).comp (W.ev w i) = _ from ?_) y
  exact ringHom_ext (fun x => by rw [RingHom.comp_apply, ev_C,ev_C,W.act_φ _ _ (h x),hj])
    (by simp [ev_X,W.act_t])

variable [Algebra A (PX.C p)] [Algebra B (PX.C p)]

def read (w : Pair p) : A[X] →+* W.R :=
  W.ev w (algebraMap A Ω)

lemma read_C (w) (x : A) : W.read w (C x) = W.φ w (algebraMap A Ω x) :=
  W.ev_C ..

lemma read_X (w) : W.read w (X : A[X]) = W.t w :=
  W.ev_X ..

lemma θ_read (w) (y : A[X]) : W.θ (W.read w y) = algebraMap A Ω (y.coeff 0) :=
  W.θ_ev ..

lemma read_map (w) (f : A →+* B) (h : (algebraMap B Ω).comp f = algebraMap A Ω) (y) :
    W.read w (y.map f) = W.read w y := by rw [read, W.ev_map,h,read]

end Read

lemma act_read (w) (g : G) {E : IF} [Algebra.IsAlgebraic K E] (h : Fix g E)
    (y : Polynomial E) :
    W.act g (W.read w y) = W.read (w.turn g) y :=
  W.act_ev _ _ _ _ (fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom E.val)
    (fun x => h _ x.prop) _

end Window
end OAI.NumberTheory.Transcendence.Deep.N
end
end

/-!
# One-branch costs

A bound at a branch together with control of variations relative to that
branch above a given depth. Also a uniform cost bound for powers of `t`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial
open Ultrametric

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p

def δ (p n : ℕ) : ℝ := (p^n : ℝ)⁻¹

lemma δ_pos (p : ℕ) [Fact p.Prime] (n) : 0 < δ p n :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans (one_lt_p p)) _)
lemma δ_le (p : ℕ) [Fact p.Prime] (n) : δ p n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_p p).le)
@[simp] lemma δ_zero (p) : δ p 0 = 1 := by simp [δ]
lemma δ_add (p m n) : δ p (m+n) = δ p m * δ p n := by rw [δ,pow_add,mul_inv]; rfl
lemma δ_anti (p : ℕ) [Fact p.Prime] : Antitone (δ p) := by
  intro i j hij; unfold δ
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans (one_lt_p p)) _)
    (pow_le_pow_right₀ (one_lt_p p).le hij)

/-- Cost bound for an R-valued family. -/
structure Cost {R : Type*} [NormedAddCommGroup R] (w : Pair p) (j : ℕ)
    (f : Pair p → R) (M : ℝ) : Prop where
  bound : ‖f w‖ ≤ M
  lip {n : ℕ} {v} : w.Near v (j+n) → ‖f w - f v‖ ≤ M * δ p n

namespace Cost

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
variable {f g : Pair p → R} {w v : Pair p} {j k : ℕ} {M N : ℝ}

section
omit [IsUltrametricDist R]

lemma nonneg (hf : Cost w j f M) : 0 ≤ M := (norm_nonneg _).trans hf.bound

lemma const {x : R} (hx : ‖x‖ ≤ M) : Cost w j (fun _ => x) M :=
  ⟨hx,fun _ => by
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hx) (δ_pos ..).le⟩

lemma mono (hf : Cost w j f M) (h : M ≤ N) : Cost w j f N :=
  ⟨hf.bound.trans h, fun e => (hf.lip e).trans (mul_le_mul_of_nonneg_right h (δ_pos ..).le)⟩

lemma weaken (hf : Cost w j f M) (h : j ≤ k) : Cost w k f M :=
  ⟨hf.bound,fun e => hf.lip (e.mono (by omega))⟩

lemma congr (hf : Cost w j f M) (e : ∀ v, w.Near v j → f v = g v) :
    Cost w j g M := by
  constructor
  · rw [← e _ (w.near _)]
    exact hf.bound
  · intro n v h
    rw [← e _ (w.near _), ← e _ (h.mono (Nat.le_add_right _ _))]
    exact hf.lip h

end

lemma near (hf : Cost w j f M) (h : w.Near v j) : ‖f v‖ ≤ M := by
  have h' := hf.lip (n := 0) h
  rw [δ_zero,mul_one] at h'
  simpa using sub_le_of hf.bound h'

lemma add (hf : Cost w j f M) (hg : Cost w j g M) :
    Cost w j (fun v => f v + g v) M := by
  refine ⟨add_le_of hf.bound hg.bound, fun h => ?_⟩
  rw [add_sub_add_comm]
  exact add_le_of (hf.lip h) (hg.lip h)

lemma sub (hf : Cost w j f M) (hg : Cost w j g M) :
    Cost w j (fun v => f v - g v) M := by
  refine ⟨sub_le_of hf.bound hg.bound, fun h => ?_⟩
  rw [sub_sub_sub_comm]
  exact sub_le_of (hf.lip h) (hg.lip h)

lemma mul (hf : Cost w j f M) (hg : Cost w j g N) :
    Cost w j (fun v => f v * g v) (M * N) := by
  constructor
  · exact (norm_mul_le ..).trans (mul_le_mul hf.bound hg.bound (norm_nonneg _) hf.nonneg)
  · intro n v h
    refine trans_le_of (y := f w * g v) ?_ ?_
    · rw [← mul_sub,mul_assoc]
      exact (norm_mul_le ..).trans (mul_le_mul hf.bound (hg.lip h) (norm_nonneg _) hf.nonneg)
    · rw [← sub_mul,mul_right_comm]
      exact (norm_mul_le ..).trans (mul_le_mul (hf.lip h)
        (hg.near (h.mono (Nat.le_add_right _ _))) (norm_nonneg _)
        (mul_nonneg hf.nonneg (δ_pos ..).le))

lemma pow [NormOneClass R] (hf : Cost w j f M) (h : ∀ v, ‖f v‖ ≤ 1)
    (hM : 1 ≤ M) (k : ℕ) : Cost w j (fun v => f v ^ k) M :=
  ⟨(short_pow (h _) _).trans hM,
    fun e => (Gauss.pow_sub_le (h _) (h _) _).trans (hf.lip e)⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Pair p → R} (h : 0 ≤ M)
    (hf : ∀ i ∈ s, Cost w j (f i) M) :
    Cost w j (fun v => ∑ i ∈ s, f i v) M := by
  constructor
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h (fun i hi => (hf i hi).bound)
  · intro n v e
    rw [← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg h (δ_pos ..).le) (fun i hi => (hf i hi).lip e)

end Cost

namespace Window
variable (W : Window p l)

lemma cost_tz (w j) :
    Cost w j (fun v => W.tz v j) (max l 1 : ℝ) :=
  ⟨(W.norm_tz ..).trans (le_max_right ..),
    fun h => (W.tz_lip h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (δ_pos ..).le)⟩

lemma cost_tx (w j) :
    Cost w j (fun v => W.tx v j) (max l 1 : ℝ) :=
  ⟨(W.norm_tx ..).trans (le_max_right ..),
    fun h => (W.tx_lip h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (δ_pos ..).le)⟩

lemma bounded_t : ∃ M, 1 ≤ M ∧ ∀ w, Cost w 0 W.t M := by
  let c (i : ℕ) := algebraMap ℚ W.R ((-1 : ℚ)^(i+1) / i)
  obtain ⟨C,hC⟩ : ∃ C, ∀ i ∈ Finset.range l, ‖c i‖ ≤ C := by
    obtain ⟨C,h⟩ := ((Finset.range l).finite_toSet.image (fun i => ‖c i‖)).bddAbove
    exact ⟨C,fun i hi => h ⟨i,hi,rfl⟩⟩
  refine ⟨max C 1 * max (l:ℝ) 1, one_le_mul_of_one_le_of_one_le
    (le_max_right ..) (le_max_right ..), ?_⟩
  intro w
  simp_rw [funext W.formula,Algebra.smul_def]
  refine Cost.sum (by positivity) fun i hi => ?_
  refine (Cost.const ((hC i hi).trans (le_max_left ..))).mul ?_
  exact ((W.cost_tz w 0).sub (Cost.const
    (norm_one.le.trans (le_max_right ..)))).pow
    (fun _ => sub_le_of (W.norm_tz ..) norm_one.le)
    (le_max_right ..) i

lemma isUnit_of (a) (ha : W.θ a ≠ 0) : IsUnit a := by
  obtain ⟨b,hb⟩ := W.surj (W.θ a)⁻¹
  have h : IsNilpotent (1 - a*b) :=
    ⟨_, W.ker_nil _ (by rw [map_sub,map_mul,hb,mul_inv_cancel₀ ha,map_one,sub_self])⟩
  exact isUnit_of_mul_isUnit_left (show IsUnit (a*b) by simpa using h.isUnit_one_sub)

lemma unique_root {a b} {n : ℕ} (hn : n ≠ 0) (ha : W.θ a ≠ 0)
    (he : W.θ a = W.θ b) (h : a^n = b^n) : a = b := by
  have hu : IsUnit (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) := by
    apply W.isUnit_of
    simp_rw [map_sum,map_mul,map_pow,← he,← pow_add]
    have h' (i : ℕ) (hi : i ∈ Finset.range n) :
        W.θ a ^ (i + (n - 1 - i)) = W.θ a ^ (n - 1) := by
      rw [show i + (n - 1 - i) = n-1 by simp at hi; omega]
    rw [Finset.sum_congr rfl h', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ ha)
  apply sub_eq_zero.mp
  rw [← hu.mul_right_eq_zero, geom_sum₂_mul, h, sub_self]

lemma bounded_low :
    ∃ M, 1 ≤ M ∧ ∀ x : Ω, x^p = 1 → ∀ w, Cost w 0 (fun v => W.φ v x) M := by
  rcases isEmpty_or_nonempty (Pair p) with h | ⟨⟨w⟩⟩
  · exact ⟨1,le_rfl,fun _ _ v => isEmptyElim v⟩
  have h : {x : Ω | x^p = 1}.Finite := by
    simpa [IsRoot.def,sub_eq_zero] using
      finite_setOfPred_isRoot ((monic_X_pow_sub_C (1 : Ω) (NeZero.ne p)).ne_zero)
  obtain ⟨C,hC⟩ := (h.image (fun x => ‖W.φ w x‖)).bddAbove
  refine ⟨max C 1,le_max_right ..,fun x hx v =>
    (Cost.const ((hC ⟨x,hx,rfl⟩).trans (le_max_left ..))).congr ?_⟩
  intro v _
  have hx₀ : x ≠ 0 := fun h => zero_ne_one (by rwa [h,zero_pow (NeZero.ne p)] at hx : (0:Ω) = 1)
  exact W.unique_root (NeZero.ne p) (by rwa [W.θ_φ]) (by simp [θ_φ])
    (by rw [← map_pow, ← map_pow, hx,map_one,map_one])

structure Ample (r : ℝ) : Prop where
  one : 1 ≤ r
  p_le : p ≤ r
  l_le : l ≤ r
  t_cost (w) : Cost w 0 W.t r
  low (x : Ω) : x^p = 1 → ∀ w, Cost w 0 (fun v => W.φ v x) r
  symbol (w) (i : ℕ) : i < l → ∀ a, ‖W.θ a‖ ≤ r * ‖W.t w ^ i * a‖

lemma exists_ample : ∃ r, W.Ample r := by
  obtain ⟨b,hb,ht⟩ := W.bounded_t
  obtain ⟨c,_,hc⟩ := W.bounded_low
  obtain ⟨d,_,hd⟩ := W.symbol
  refine ⟨max (max b c) (max d (max (p:ℝ) l)), ⟨?_,?_,?_,
    fun w => (ht w).mono ?_, fun x hx w => (hc x hx w).mono ?_,
    fun w i hi a => (hd w i hi a).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩⟩
  · exact hb.trans ((le_max_left ..).trans (le_max_left ..))
  all_goals simp

def base := W.exists_ample.choose

lemma ample : W.Ample W.base := W.exists_ample.choose_spec

lemma one_le : 1 ≤ W.base := W.ample.one
lemma nn : 0 ≤ W.base := zero_le_one.trans W.one_le

lemma cost_t (w j k) : Cost w j (fun v => W.t v ^ k) W.base :=
  ((W.ample.t_cost w).weaken j.zero_le).pow W.norm_t W.one_le _

lemma cost_φ_Y (w : Pair p) (j) {x : Ω} (hx : x ∈ w.Y j) :
    Cost w j (fun v => W.φ v x) (W.base * ‖x‖) := by
  constructor
  · rw [(W.φ_on_Y (w.near j)).1 _ hx]
    exact le_mul_of_one_le_left (norm_nonneg _) W.one_le
  · intro n v h
    rw [mul_comm W.base,mul_assoc]
    exact (W.φ_Y_lip h hx).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right W.ample.l_le (δ_pos ..).le) (norm_nonneg _))

/-- Lifts available at a level, including controlled variations. -/
def Cheap (w : Pair p) (j : ℕ) (E : IF) (M : ℝ) : Prop :=
  ∀ x : E, ∃ y, y.coeff 0 = x ∧ Cost w j (fun v => W.read v y) (M * ‖x‖)

variable {W} {w : Pair p} {j : ℕ} {E : IntermediateField (PX.K p) (PX.C p)} {M N : ℝ}

lemma Cheap.mono (h : W.Cheap w j E M) (e : M ≤ N) : W.Cheap w j E N :=
  fun x => (h x).imp fun _ hy => ⟨hy.1, hy.2.mono
    (mul_le_mul_of_nonneg_right e (norm_nonneg _))⟩

end Window
end OAI.NumberTheory.Transcendence.Deep.N
end
end

/-! # Cheap lifts in a Kummer level

On `Tⱼ`, modify high-frequency terms by an exponential, leaving
low-frequency terms unchanged; this gives cheap lifts whose positive
coefficients are invisible to trace.
-/


noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial
open Ultrametric

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p

namespace Window

open Groups.NilSeries

lemma exp_multiple {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) (h : IsNilpotent a) (n : ℕ) :
    IsNilpotent.exp (n • a) = IsNilpotent.exp a ^ n := by
  induction n with
  | zero => simp [IsNilpotent.exp_zero]
  | succ n ih =>
    rw [succ_nsmul, IsNilpotent.exp_add_of_commute (Commute.all ..) _ h, ih, pow_succ]
    rw [nsmul_eq_mul]
    obtain ⟨k,hk⟩ := h
    exact ⟨k,by rw [mul_pow,hk,mul_zero]⟩

def series (l : ℕ) (r : ℚ) : ℚ[X] :=
  ∑ i ∈ Finset.range l, C ((i.factorial : ℚ)⁻¹) * (C r * X) ^ i

variable (W : Window p l)

include W in
lemma l_pos : 0 < l := by
  by_contra! h
  have hn := W.ker_nil 0 (map_zero _)
  obtain rfl : l = 0 := by omega
  simpa using congrArg norm hn

lemma series_constant (hl : 0 < l) (r : ℚ) : constantCoeff (series l r) = 1 := by
  obtain _|l := l
  · omega
  simp [series, Finset.sum_range_succ',pow_succ]

lemma exp_t (w : Pair p) : IsNilpotent.exp (W.t w) = W.tz w 0 := by
  have h : (W.tz w 0 - 1)^l = 0 :=
    W.ker_nil _ (by rw [map_sub,map_one,W.θ_tz]; simpa [sub_eq_zero] using w.zpow 0)
  rw [W.formula, ← logOnePlus_eq_sum h, exp_logOnePlus ⟨_,h⟩, sub_add_cancel]

def adjust (p l j : ℕ) := series l (((p^j : ℕ) : ℚ)⁻¹)

lemma adjust_read (w j) :
    W.read w (adjust p l j) ^ (p^j) = W.tz w 0 := by
  let r : ℚ := ((p^j : ℕ) : ℚ)⁻¹
  let a := r • W.t w
  have ha : a^l = 0 := by
    unfold a
    rw [Algebra.smul_def,mul_pow,W.t_nil,mul_zero]
  have sc (c : ℚ) : W.φ w (algebraMap ℚ Ω c) = algebraMap ℚ W.R c :=
    DFunLike.congr_fun (Subsingleton.elim ((W.φ w).comp (algebraMap ℚ Ω)) _) _
  have he : W.read w (adjust p l j) = IsNilpotent.exp a := by
    rw [IsNilpotent.exp_eq_sum ha]
    simp only [adjust,series,map_sum,map_mul,read_C,sc,map_pow,read_X,a,r,Algebra.smul_def]
  rw [he, ← exp_multiple _ ⟨_,ha⟩]
  unfold a
  rw [← smul_assoc, nsmul_eq_mul]
  dsimp only [r]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne _)), one_smul, exp_t]

lemma adjust_θ (w j) : W.θ (W.read w (adjust p l j)) = 1 := by
  rw [θ_read, ← constantCoeff_apply, adjust, series_constant W.l_pos,map_one]

lemma adjust_eq (w j) : W.φ w (w.z j) * W.read w (adjust p l j) = W.tz w j := by
  symm
  apply W.unique_root (NeZero.ne (p^j))
  · rw [θ_tz]
    exact norm_ne_zero_iff.mp (by simp)
  · rw [map_mul,W.adjust_θ,mul_one,θ_φ,θ_tz]
  · rw [mul_pow,← map_pow,w.zpow,map_one,one_mul,W.adjust_read]
    simpa using W.tz_pow w 0 j

/-! ## Accounting for trace -/

def Clean (E : IF) (y : Polynomial E) : Prop :=
  ∀ k : ℕ, k ≠ 0 → Algebra.trace K E (y.coeff k) = 0

variable (w : Pair p) (j : ℕ)

def Gain (x : Ω) (B : ℝ) : Prop :=
  ∃ y : Polynomial (w.T j), ((y.coeff 0) : Ω) = x ∧
    Cost w j (fun v => W.read v y) B ∧ Clean _ y

lemma clean_const {E : IF} (x : E) : Clean E (C x) := by
  intro k hk; simp [coeff_C,hk]

open scoped Ultrametric.SubfieldInstances

lemma trace_zero (hj : 0 < j) (i : ℕ) (hi : ¬ p^(j-1) ∣ i) (c : w.Y j) :
    Algebra.trace K (w.Layer j) (c • (w.ζ j ^ i)) = 0 := by
  rw [← Algebra.trace_trace (S := ↥(w.Y j)),map_smul,w.trace_pow _ hj i hi,smul_zero,map_zero]

lemma gain_low (hj : 0 < j) (i : ℕ) (hi : p^(j-1) ∣ i) (c : w.Y j) :
    W.Gain w j (c * w.z j ^ i) ((W.base * ‖c‖) * W.base) := by
  have hp : (w.z j ^ i) ^ p = 1 := by
    obtain ⟨a,rfl⟩ := hi
    rw [mul_comm,← pow_mul,mul_assoc, ← pow_succ, Nat.sub_add_cancel hj,
      mul_comm a,pow_mul,w.zpow,one_pow]
  let a : w.T j := ⟨_,mul_mem (w.YT j c.prop) (pow_mem (w.zmem _ ) i)⟩
  refine ⟨C a, by rw [coeff_C_zero],
    ((W.cost_φ_Y w j c.prop).mul
      ((W.ample.low _ hp w).weaken j.zero_le)).congr ?_, clean_const a⟩
  intro v _
  rw [← map_mul,read_C]; rfl

lemma gain_term (hj : 0 < j) (i : ℕ) (c : w.Y j) :
    W.Gain w j (c * w.z j ^ i) ((W.base * ‖c‖) * W.base) := by
  by_cases hi : p^(j-1) ∣ i
  · exact W.gain_low w j hj i hi c
  let a : w.T j := (c • (w.ζ j ^ i) : w.Layer j)
  refine ⟨C a * (adjust p l j ^ i).map (algebraMap ℚ _), ?_, ?_, ?_⟩
  · rw [coeff_C_mul,coeff_map,← constantCoeff_apply,map_pow,adjust,
        series_constant W.l_pos,one_pow,map_one,mul_one]; rfl
  · refine ((W.cost_φ_Y w j c.prop).mul
      (((W.cost_tz w j).mono (max_le W.ample.l_le W.one_le)).pow
        (fun v => W.norm_tz v j) W.one_le i)).congr ?_
    intro v h
    rw [map_mul,read_C,W.read_map _ _ (Subsingleton.elim ..),map_pow]
    change _ = W.φ v (c * w.z j ^ i) * _
    rw [map_mul,h.2,map_pow,mul_assoc, ← mul_pow,adjust_eq]
  · intro k _
    rw [coeff_C_mul,coeff_map]
    generalize (adjust p l j ^ i).coeff k = q
    change Algebra.trace K (w.Layer j) ((c • (w.ζ j ^ i)) * algebraMap ℚ _ q) = _
    rw [mul_comm, IsScalarTower.algebraMap_apply ℚ (w.Y j) _, ← Algebra.smul_def, smul_smul]
    exact trace_zero _ _ hj _ hi _

lemma full_sum (hj : 0 < j) (x : w.T j) :
    ∃ (n : ℕ) (c : Fin n → w.Y j),
      (∀ i, ‖c i‖ ≤ p * ‖x‖) ∧
      ∑ i, (c i : Ω) * w.z j ^ (i : ℕ) = x := by
  obtain ⟨r,y,hy,he,hr⟩ := scale_rat (x : Ω)
  by_cases h : (r:Ω) = 0
  · rw [h,zero_mul] at he
    exact ⟨0, Fin.elim0, fun i => i.elim0, by simp [← he]⟩
  have hm (E : IF) : (r:Ω) ∈ E := by simp
  have hym : y ∈ w.T j := by
    rw [← mul_div_cancel_left₀ y h, he]
    exact (w.T j).div_mem x.prop (hm _)
  obtain ⟨n,c,hc,rfl⟩ := w.exists_sum j hym hj hy
  let a : w.Y j := ⟨(r:Ω), hm _⟩
  refine ⟨n,fun i => a * c i, fun i => ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc i)).trans hr
  · rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)

lemma gain (hj : 0 < j) (x : w.T j) :
    W.Gain w j x (W.base ^ 3 * ‖x‖) := by
  obtain ⟨n,c,hc,he⟩ := full_sum w j hj x
  choose y h₀ h₁ h₂ using fun i => W.gain_term w j hj (i : Fin n) (c i)
  refine ⟨∑ i, y i, ?_, ?_, ?_⟩
  · rw [finsetSum_coeff, coe_sum, ← he]
    exact Finset.sum_congr rfl (fun i _ => h₀ i)
  · have := W.nn
    simp_rw [map_sum]
    refine Cost.sum (by positivity) fun i _ => (h₁ i).mono ?_
    rw [show W.base ^ 3 * ‖x‖ = W.base * (W.base * ‖x‖) * W.base by ring]
    gcongr
    exact (hc i).trans (mul_le_mul_of_nonneg_right W.ample.p_le (norm_nonneg _))
  · intro k hk
    rw [finsetSum_coeff,map_sum]
    exact Finset.sum_eq_zero (fun i _ => h₂ i k hk)

/-- Cheap lifts with positive coefficients invisible to trace. -/
public theorem clean_lift (hj : 0 < j) (x : w.T j) :
    ∃ y, y.coeff 0 = x ∧ Cost w j (fun v => W.read v y) (W.base ^ 3 * ‖x‖) ∧
      ∀ k : ℕ, k ≠ 0 → Algebra.trace K _ (y.coeff k) = 0 :=
  (W.gain w j hj x).imp fun _ h => ⟨Subtype.ext h.1,h.2⟩

public theorem cheap_T (hj : 0 < j) :
    W.Cheap w j (w.T j) (W.base ^ 3) :=
  fun x => (W.clean_lift w j hj x).imp fun _ h => ⟨h.1,h.2.1⟩

end Window

end OAI.NumberTheory.Transcendence.Deep.N
