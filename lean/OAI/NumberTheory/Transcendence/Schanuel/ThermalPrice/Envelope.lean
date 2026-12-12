module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Cone

/-!
## Cost envelope as a starting point for extraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace Envelope

section

variable (v : Profile) (c : LocalIndex K) (t w : ℝ)
variable [Fintype X] [Nonempty X] (L : Layout Plane X)

def offers (x : X → K) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → X → K), ∑ i, y i = x ∧
    r = ∑ i, cost v c t L (y i) ^ w⁻¹}

def val (x : X → K) := sInf (offers v c t w L x)

lemma single (x : X → K) : cost v c t L x ^ w⁻¹ ∈ offers v c t w L x :=
  ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩

lemma nonempty (x : X → K) : (offers v c t w L x).Nonempty := ⟨_, single ..⟩

lemma lower (x : X → K) : 0 ∈ lowerBounds (offers v c t w L x) := by
  rintro _ ⟨I,_,y,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cost_nn ..) _

lemma glb (x : X → K) : IsGLB (offers v c t w L x) (val v c t w L x) :=
  isGLB_csInf (nonempty ..) ⟨_, lower ..⟩

lemma nn (x : X → K) : 0 ≤ val v c t w L x := (glb ..).2 (lower ..)

@[simp] lemma zero : val v c t w L 0 = 0 := by
  refine le_antisymm ((glb ..).1 ?_) (nn ..)
  exact ⟨Empty,inferInstance,0,by simp,by simp⟩

lemma plus (x y : X → K) :
    val v c t w L (x+y) ≤ val v c t w L x + val v c t w L y := by
  apply ((glb ..).add (glb ..)).2
  rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  exact (glb ..).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩

end

lemma sub_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (s : Finset I) : (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (ha i)
      (Finset.sum_nonneg fun _ _ => ha _) hq.le hq1).trans (add_le_add le_rfl ih)

lemma rms [Fintype I] [Nonempty I] {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ i, a i ^ 2 ≤ Fintype.card I * b ^ 2) :
    ∑ i, a i ^ q ≤ Fintype.card I * b ^ q := by
  have e (x : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (q/2) = x ^ q := by
    rw [← Real.rpow_natCast_mul hx]; congr 1; push_cast; ring
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have j := (Real.concaveOn_rpow (p := q/2) (by positivity) (by linarith)).le_map_sum
    (t := Finset.univ) (p := fun i => a i ^ 2) (w := fun _ => (Fintype.card I : ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum, fun i => e _ (ha i)] at j
  rw [← e b hb, ← inv_mul_le_iff₀ hn]
  exact j.trans (Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ hn).mpr h)
    (by positivity))

variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma fee (v : Profile) (c : LocalIndex K) (t w : ℝ) (L : Layout Plane X) (x : X → K) :
    cost v c t L x ^ w⁻¹ = cold v L x ^ w⁻¹ * obs c x ^ (t/w) := by
  rw [cost, Real.mul_rpow (cold_nn ..) (Real.rpow_nonneg (obs_nn ..) _),
    ← Real.rpow_mul (obs_nn ..), div_eq_mul_inv]

variable [NumberField K]

lemma low (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w)
    (L : Layout Plane X) (x : X → K) :
    obs c x ^ (t/w) ≤ val v c t w L x := by
  have wp := ht.trans_le hw
  apply (glb ..).2
  rintro _ ⟨I,_,y,rfl,rfl⟩
  refine (Real.rpow_le_rpow (obs_nn ..) (obs_sum c y) (by positivity)).trans ?_
  refine (sub_sum (by positivity) ((div_le_one wp).mpr hw) (fun _ => obs_nn ..) _).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [fee]
  by_cases hy : y i = 0
  · simp [hy,Real.zero_rpow (show t/w ≠ 0 by positivity)]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (obs_nn ..) _)
    (Real.one_le_rpow (cold_one_le _ _ hy) (by positivity))

lemma cool_sum (ht : 0 < t) (hw : t ≤ w) [Fintype I] [Nonempty I]
    {M : I → Matrix X Y K} {a b : ℝ}
    (ha : ∀ i, cold v (LX.prod LY) (vec (M i)) ≤ a) (hb : MeanBound c M b) (y) :
    ∑ i, cost v c t LX (M i *ᵥ y) ^ w⁻¹ ≤
    Fintype.card I * ((a * b ^ t) ^ w⁻¹ * cost v c t LY y ^ w⁻¹) := by
  have wp := ht.trans_le hw
  have ap := (cold_nn ..).trans (ha (Classical.arbitrary _))
  simp only [fee]
  calc
    _ ≤ (a * cold v LY y) ^ w⁻¹ * ∑ i, obs c (M i *ᵥ y) ^ (t/w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (cold_nn ..) ((cold_contract ..).trans
            (mul_le_mul_of_nonneg_right (ha i) (cold_nn ..))) (by positivity))
          (Real.rpow_nonneg (obs_nn ..) _)
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left
          (rms (by positivity) ((div_le_one wp).mpr hw) (fun _ => obs_nn ..)
            (mul_nonneg hb.1 (obs_nn ..)) (hb.sq y))
          (Real.rpow_nonneg (mul_nonneg ap (cold_nn ..)) _)).trans (le_of_eq ?_)
        rw [Real.mul_rpow ap (cold_nn ..), Real.mul_rpow hb.1 (obs_nn ..),
          Real.mul_rpow ap (Real.rpow_nonneg hb.1 _), ← Real.rpow_mul hb.1, div_eq_mul_inv]
        ring

lemma pay (ht : 0 < t) (hw : t ≤ w) {x y d}
    (D : Transform v c t LY y LX x d) :
    val v c t w LX x ≤ d ^ w⁻¹ * val v c t w LY y := by
  apply ((glb ..).mul_left (Real.rpow_nonneg D.nn _)).2
  rintro _ ⟨_,⟨J,_,z,rfl,rfl⟩,rfl⟩
  obtain @⟨I,_,_,M,a,b,ha,hb,e⟩ := D
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  calc
    _ ≤ ∑ i, ∑ j, cost v c t LX (M i *ᵥ z j) ^ w⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i _ => (glb ..).1
          ⟨J,inferInstance, fun j => M i *ᵥ z j, ?_,rfl⟩
        rw [← Matrix.mulVec_sum, e]
    _ ≤ _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => cool_sum ht hw ha hb (z j)

lemma mono (ht : 0 < t) (hw : t ≤ w) {x : X → K} {y : Y → K} (v : Profile) (c : LocalIndex K)
    (e : planeTensor LX x = planeTensor LY y) :
    val v c t w LX x ≤ val v c t w LY y := by
  rcases Raw.obj_eq.mp e with ⟨f,h,h'⟩ | ⟨hx,hy⟩
  · simpa using pay ht hw (v := v) (c := c) (x := x) (y := y) (LX := LX) (LY := LY)
      (.pull h f.injective h')
  · simp [show x = 0 from hx, show y = 0 from hy]

theorem start (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w) :
    ∃ p, Admits v c t w p ∧ p 1 = 1 ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        p (planeTensor L x) = val v c t w L x := by
  have h (s : PlaneTensor K) : ∃ r, ∀ {A : Type} [Fintype A] [Nonempty A]
      (L : Layout Plane A) (x : A → K), s = planeTensor L x → r = val v c t w L x := by
    induction s using planeTensor_ind with
    | mk L y =>
      exact ⟨_, fun _ _ e => le_antisymm (mono ht hw v c e) (mono ht hw v c e.symm)⟩
  choose p hp using h
  have e {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K) :=
    hp _ L x rfl
  refine ⟨p, ⟨?_,?_,?_,?_⟩, ?_, @e⟩
  · intro s
    induction s using planeTensor_ind
    rw [e]; exact nn ..
  · rw [← (planeTensor_zero (LX := ground)).mpr rfl, e, zero]
  · intros; simp only [e]; exact plus ..
  · intros; simp only [e]; exact pay ht hw ‹_›
  · rw [← planeTensor_ground, e]
    apply le_antisymm
    · simpa [cost_ground] using (glb ..).1 (single v c t w ground 1)
    · simpa [obs_unit] using low v c ht hw ground 1

end Envelope
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
