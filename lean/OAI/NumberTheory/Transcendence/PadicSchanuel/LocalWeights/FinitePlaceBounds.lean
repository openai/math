module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.CoefficientBounds

/-!
# Constructing lower bounds at finite places

The closed cone of local coefficient constraints separates from
lower bounds incompatible with the finite-place obstruction. The
resulting local weights satisfy the contraction and addition estimates
used to construct a nonarchimedean thermal price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

/-- Cone of prices in 1/w units. -/
@[mk_iff]
structure Cone (v : Profile) (c : FinPlace K) (w : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  nn (s : _) : 0 ≤ p s
  zero : p 0 = 0
  plus {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K) :
    p (planeTensor L (x + y)) ≤ p (planeTensor L x) + p (planeTensor L y)
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : KernelBound v c L x N y d) :
    p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)

namespace Cone
variable {p q : PlaneTensor K → ℝ}

lemma add (hp : Cone v c w p) (hq : Cone v c w q) : Cone v c w (p + q) where
  nn _ := add_nonneg (hp.nn _) (hq.nn _)
  zero := by simp [hp.zero, hq.zero]
  plus L x y := by
    simp only [Pi.add_apply]
    exact (add_le_add (hp.plus ..) (hq.plus ..)).trans (add_add_add_comm ..).le
  pay h := by
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hp.pay h) (hq.pay h)

lemma smul (hp : Cone v c w p) (a : ℝ) (ha : 0 ≤ a) :
    Cone v c w (a • p) where
  nn _ := mul_nonneg ha (hp.nn _)
  zero := by simp [hp.zero]
  plus L x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp.plus ..) ha
  pay h := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hp.pay h) ha).trans (mul_left_comm ..).le

lemma shift (hp : Cone v c w p) (s : PlaneTensor K) :
    Cone v c w (p ∘ (· * s)) := by
  induction s using planeTensor_ind with
  | mk L z =>
    refine ⟨fun _ => hp.nn _, by simp [hp.zero], ?_, ?_⟩
    · intro X _ _ N x y
      simp only [Function.comp_apply, ← planeTensor_tmul,
        show tmul (x+y) z = tmul x z + tmul y z from funext fun _ => add_mul ..]
      exact hp.plus ..
    · intro X Y _ _ _ _ _ _ _ _ _ h
      exact hp.pay (h.right L z)

lemma closed (v : Profile) (c : FinPlace K) (w : ℝ) : IsClosed {p | Cone v c w p} := by
  simp only [cone_iff, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const
  all_goals
    repeat' refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

def cone (v : Profile) (c : FinPlace K) (w : ℝ) : Extract (PlaneTensor K) where
  ok := Cone v c w
  e := 1
  act x y := y * x
  nonneg hp := hp.nn
  smul hp := hp.smul
  add hp hq := hp.add hq
  shift hp := hp.shift
  unit _ _ := congrArg _ (one_mul _)
  commute _ _ _ _ := congrArg _ (mul_right_comm ..)
  bound s := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => hp.pay (.upper _ _ _ _)⟩
  closed := closed ..

lemma find (hp : Cone v c w p) (he : p 1 = 1) (s : PlaneTensor K) :
    ∃ q, Cone v c w q ∧ q 1 = 1 ∧ (∀ x y, q (x*y) = q x * q y) ∧
      ∀ b, q s < b → ∀ᶠ n : ℕ in atTop, p (s ^ n) < b ^ n := by
  let E := cone v c w
  obtain ⟨q,⟨hq,hu⟩,hm,h⟩ := E.find (p := p) ⟨hp,he⟩ s
  refine ⟨q,hq,hu, fun x y => (hm y x).trans (mul_comm ..), ?_⟩
  have iter (n) : (E.act s)^[n] E.e = s ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; rfl
  simpa only [iter] using h

end Cone

namespace Draw

section

variable (v : Profile) (c : FinPlace K) (w : ℝ)
variable (L : Layout Plane X)

def offers (x : X → K) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → X → K), ∑ i, y i = x ∧
    r = ∑ i, cap v c L (y i) ^ w⁻¹}

def val (x : X → K) := sInf (offers v c w L x)

lemma single (x : X → K) : cap v c L x ^ w⁻¹ ∈ offers v c w L x :=
  ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩

lemma nonempty (x : X → K) : (offers v c w L x).Nonempty := ⟨_, single ..⟩

variable [Fintype X] [Nonempty X]

lemma lower (x : X → K) : 0 ∈ lowerBounds (offers v c w L x) := by
  rintro _ ⟨I,_,y,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cap_nn ..) _

lemma glb (x : X → K) : IsGLB (offers v c w L x) (val v c w L x) :=
  isGLB_csInf (nonempty ..) ⟨_, lower ..⟩

lemma nn (x : X → K) : 0 ≤ val v c w L x := (glb ..).2 (lower ..)

@[simp] lemma zero : val v c w L 0 = 0 := by
  refine le_antisymm ((glb ..).1 ?_) (nn ..)
  exact ⟨Empty,inferInstance,0,by simp,by simp⟩

lemma plus (x y : X → K) :
    val v c w L (x+y) ≤ val v c w L x + val v c w L y := by
  apply ((glb ..).add (glb ..)).2
  rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  exact (glb ..).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩

end

lemma par_val (v : Profile) (c : FinPlace K) (hw : 0 < w) :
    val v c w ground 1 = 1 := by
  have unit : c.place.abvMax (1 : Unit → K) = 1 := by
    obtain ⟨i,hi⟩ := c.place.exists_eq_abvMax (Set.finite_range (1 : Unit → K))
    rw [← hi]; exact map_one _
  apply le_antisymm
  · simpa [cap,unit] using (glb ..).1 (single v c w ground 1)
  · apply (glb ..).2
    rintro _ ⟨I,_,y,hy,rfl⟩
    obtain ⟨i,hi⟩ : ∃ i, 1 ≤ c.abv (y i ()) := by
      by_contra! h
      have e : c.abv (∑ i, y i ()) < 1 :=
        Finset.sum_induction _ (fun z => c.abv z < 1)
          (fun _ _ ha hb => (c.isNonarchimedean ..).trans_lt (max_lt ha hb))
          (by simp) (fun i _ => h i)
      rw [← Finset.sum_apply,hy,Pi.one_apply,map_one] at e
      exact lt_irrefl _ e
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => Real.rpow_nonneg (cap_nn ..) _) (Finset.mem_univ i))
    have nz : y i ≠ 0 := by rintro hz; norm_num [hz] at hi
    exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (cold_one_le v ground nz)
      (hi.trans (c.place.le_abvMax (Set.finite_range _) _))) (by positivity)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma pay (hw : 0 < w) {x y d} (D : KernelBound v c LY y LX x d) :
    val v c w LX x ≤ d ^ w⁻¹ * val v c w LY y := by
  have dn := D.nn
  apply ((glb ..).mul_left (Real.rpow_nonneg dn _)).2
  rintro _ ⟨_,⟨J,_,z,rfl,rfl⟩,rfl⟩
  obtain ⟨M,a,b,hM,hb,rfl,rfl⟩ := D
  dsimp only
  rw [Matrix.mulVec_sum, Finset.mul_sum]
  refine ((glb ..).1 ⟨J, inferInstance, fun j => M *ᵥ z j, rfl,rfl⟩).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [← Real.mul_rpow dn (cap_nn ..)]
  refine Real.rpow_le_rpow (cap_nn ..) ?_ (by positivity)
  unfold cap
  have bp := (c.abv.nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _))
  have up := mul_nonneg bp (c.place.abvMax_nonneg (z j))
  rw [mul_mul_mul_comm a]
  refine mul_le_mul ((cold_contract ..).trans
    (mul_le_mul_of_nonneg_right hM (cold_nn ..)))
    (Place.abvMax_le _ up (fun i => ?_)) (Place.abvMax_nonneg ..)
    (mul_nonneg ((cold_nn ..).trans hM) (cold_nn ..))
  refine Finset.sum_induction (fun k => M i k * z j k) (fun t => c.abv t ≤ _)
    (fun _ _ h₁ h₂ => (c.isNonarchimedean ..).trans (max_le h₁ h₂))
    (by rw [map_zero]; exact up) (fun k _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hb i k) (c.place.le_abvMax (Set.finite_range _) _) (c.abv.nonneg _) bp

lemma mono (hw : 0 < w) {x : X → K} {y : Y → K} (v : Profile) (c : FinPlace K)
    (e : planeTensor LX x = planeTensor LY y) :
    val v c w LX x ≤ val v c w LY y := by
  rcases Raw.obj_eq.mp e with ⟨f,h,h'⟩ | ⟨hx,hy⟩
  · simpa using pay hw (v := v) (c := c) (x := x) (y := y) (LX := LX) (LY := LY)
      (.pull h h')
  · simp [show x = 0 from hx, show y = 0 from hy]

theorem start (v : Profile) (c : FinPlace K) (hw : 0 < w) :
    ∃ p, Cone v c w p ∧ p 1 = 1 ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        p (planeTensor L x) = val v c w L x := by
  have h (s : PlaneTensor K) : ∃ r, ∀ {A : Type} [Fintype A] [Nonempty A]
      (L : Layout Plane A) (x : A → K), s = planeTensor L x → r = val v c w L x := by
    induction s using planeTensor_ind with
    | mk L y =>
      exact ⟨_, fun _ _ e => le_antisymm (mono hw v c e) (mono hw v c e.symm)⟩
  choose p hp using h
  have e {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K) :=
    hp _ L x rfl
  refine ⟨p, ⟨?_,?_,?_,?_⟩, ?_, @e⟩
  · intro s
    induction s using planeTensor_ind
    rw [e]; exact nn ..
  · rw [← (planeTensor_zero (LX := ground)).mpr rfl, e, zero]
  · intros; simp only [e]; exact plus ..
  · intros; simp only [e]; exact pay hw ‹_›
  · rw [← planeTensor_ground, e]
    exact par_val _ _ hw

end Draw

lemma Cone.mint {q} (hq : Cone v c w q) (he : q 1 = 1)
    (hm : ∀ s r, q (s*r) = q s * q r) (hw : 0 < w) :
    ∃ P : CoefficientWeight v c, P.HasUniformTriangleBound w ∧ ∀ s, P.val s ^ w⁻¹ = q s := by
  let p (s) := q s ^ w
  have eq (s) : p s ^ w⁻¹ = q s := Real.rpow_rpow_inv (hq.nn s) hw.ne'
  refine ⟨⟨p,{
    nn := fun _ => Real.rpow_nonneg (hq.nn _) _
    zero := by simp [p,hq.zero,Real.zero_rpow hw.ne']
    one := by simp [p,he]
    mul := by intro s r; simp [p,hm,Real.mul_rpow (hq.nn s) (hq.nn r)]
    pay := by
      intro X Y _ _ _ _ L N x y d D
      refine (Real.rpow_le_rpow (hq.nn _) (hq.pay D) hw.le).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg D.nn _) (hq.nn _),
        Real.rpow_inv_rpow D.nn hw.ne']
  }⟩, ?_, eq⟩
  intro X _ _ L x y
  let := Fintype.ofFinite X
  change p _ ^ _ ≤ p _ ^ _ + p _ ^ _
  simpa only [eq] using hq.plus L x y

variable [Fintype X] [Nonempty X]

/-- Harvested through powers -/
def Mature (P : CoefficientWeight v c) (w : ℝ) (L : Layout Plane X) (x : X → K) : Prop :=
  ∀ a, P.log L x < a → ∀ᶠ n : ℕ in atTop,
    Draw.val v c w (L.pow n) (tpow x n) < Real.exp (n * a) ^ w⁻¹

lemma draw (v : Profile) (c : FinPlace K) (wp : 0 < w)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) :
    ∃ P : CoefficientWeight v c, P.HasUniformTriangleBound w ∧ Mature P w L x := by
  obtain ⟨p,hp,he,pe⟩ := Draw.start v c wp
  obtain ⟨q,hq,hqe,hqm,high⟩ := hp.find he (planeTensor L x)
  obtain ⟨P,hP,qP⟩ := hq.mint hqe hqm wp
  refine ⟨P,hP, fun a ha => ?_⟩
  have h : q (planeTensor L x) < Real.exp a ^ w⁻¹ := by
    rw [← qP]
    exact Real.rpow_lt_rpow (P.nn _ _) ((P.exp_log L hx).symm.trans_lt (Real.exp_lt_exp.mpr ha))
      (inv_pos.mpr wp)
  filter_upwards [high _ h] with n hn
  rw [← pe, planeTensor_pow, Real.exp_nat_mul, ← Profile.pow_rpow_comm (Real.exp_pos _).le]
  exact hn

lemma extract_low (hL : L.supp ⊆ s) (hw : 0 < v.overhead s)
    {x : X → K} {a b : ℝ}
    (h : Draw.val v c (v.overhead s) L x <
      Real.exp (a + b) ^ (v.overhead s)⁻¹) :
    ∃ y, FinitePlaceNormBound c (x-y) b ∧ cold v L y ≤ Real.exp a := by
  obtain ⟨_,⟨J,_,z,rfl,rfl⟩,_,hz⟩ := (Draw.glb ..).exists_between h
  have piece (x : X → K) : ∃ y, FinitePlaceNormBound c (x-y) b ∧
      cold v L y * Real.exp b ≤ cap v c L x := by
    rcases le_total (Real.exp b) (c.place.abvMax x) with hb|hb
    · exact ⟨x, by rw [sub_self]; exact .zero, mul_le_mul_of_nonneg_left hb (cold_nn ..)⟩
    · refine ⟨0, ?_, by simpa using cap_nn v c L x⟩
      rw [sub_zero]
      exact fun i => (c.place.le_abvMax (Set.finite_range x) i).trans hb
  choose y small cheap using fun j => piece (z j)
  refine ⟨∑ j, y j, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact .sum small
  · rw [← Real.rpow_le_rpow_iff (cold_nn ..) (Real.exp_pos _).le (inv_pos.mpr hw)]
    refine (cold_sum hL hw _).trans ?_
    rw [Real.exp_add,Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le] at hz
    apply le_of_mul_le_mul_right _ (show 0 < Real.exp b ^ (v.overhead s)⁻¹ by positivity)
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hz.le
    rw [← Real.mul_rpow (cold_nn ..) (Real.exp_pos _).le]
    exact Real.rpow_le_rpow (mul_nonneg (cold_nn ..) (Real.exp_pos _).le)
      (cheap j) (by positivity)

abbrev Ledger (v : Profile) (S : Finset (FinPlace K)) :=
  (i : S) → { P : CoefficientWeight v i.val // P.HasTriangleBound }

variable {S : Finset (FinPlace K)}

def leaf (p : Ledger v S) (i : S) : CoefficientWeight v i.val := (p i).val

def excess (L : Layout Plane X) (x : X → K) (a : ℝ) (p : Ledger v S) :=
  a + weightedSum (fun i => (leaf p i).log L x - frost v L x)

lemma solvent [Gauge.ScalarCover.{0}] (hv : Seed v)
    (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) {a : ℝ} (ha : ArchimedeanNormBound x a) :
    ∃ p : Ledger v S, 0 ≤ excess L x a p := by
  obtain ⟨r,s,rs⟩ := exists_pair_ne Plane
  let u := insert r (insert s L.finite_supp.toFinset)
  have hu : 1 < u.card := Finset.one_lt_card.mpr ⟨r,by simp [u],s,by simp [u],rs⟩
  have hL : L.supp ⊆ u := fun i hi => by simp [u,hi]
  have hw := hv.tight.pos hu
  choose P hp hg using fun i : S => draw v i.val hw L hx.ne
  let f (i : S) := (P i).log L x - frost v L x
  let g (δ : ℝ) := a + weightedSum (fun i => f i + 2*δ)
  refine ⟨fun i => ⟨P i,(P i).sharpen hv.tight hw (hp i)⟩, ?_⟩
  change 0 ≤ a + weightedSum f
  suffices 0 ≤ g 0 by simpa [g] using this
  have cont : Continuous g := by unfold g weightedSum; fun_prop
  refine ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0))
    (eventually_nhdsWithin_of_forall fun δ (hd : 0 < δ) =>
      add_weightedSum_nonneg_of_tensorPowerSplitting hv L x hx ha hd (fun i => ?_))
  have h : (P i).log L x < frost v L x - δ + (f i + 2*δ) := by
    unfold f; linarith only [hd]
  filter_upwards [hg i _ h] with n hn
  exact extract_low ((L.supp_pow n).trans hL) hw (by rwa [← mul_add])

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
