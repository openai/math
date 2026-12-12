module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlaceBound
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# Local coefficient bounds over a number field

A local weight is multiplicative on the tensor algebra and is bounded
under matrix contraction by a product of a cold-price bound and a
nonarchimedean matrix bound. The absolute value at a finite place
extends the usual absolute value of the underlying p-adic numbers.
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

/-- Upper bound. -/
def cap (v : Profile) (c : FinPlace K) (L : Layout Plane X) (x : X → K) :=
  cold v L x * c.place.abvMax x

section
variable [Fintype Y]

/-- Inheritance through a matrix kernel. -/
def KernelBound (v : Profile) (c : FinPlace K)
    (R : Layout Plane Y) (y : Y → K) (L : Layout Plane X) (x : X → K) (d : ℝ) : Prop :=
  ∃ (M : Matrix X Y K) (a b : ℝ), cold v (L.prod R) (vec M) ≤ a ∧
    (∀ i j, c.abv (M i j) ≤ b) ∧ M *ᵥ y = x ∧ d = a * b
end

lemma cap_nn [Finite X] [Nonempty X] (v : Profile) (c : FinPlace K)
    (L : Layout Plane X) (x : X → K) : 0 ≤ cap v c L x :=
  mul_nonneg (cold_nn ..) (Place.abvMax_nonneg ..)

namespace KernelBound
open scoped Kronecker
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {x : X → K} {y : Y → K} {d : ℝ}

lemma nn (D : KernelBound v c LY y LX x d) : 0 ≤ d := by
  obtain ⟨_,_,_,hc,hb,_,rfl⟩ := D
  exact mul_nonneg ((cold_nn ..).trans hc)
    ((c.abv.nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _)))

lemma upper (v : Profile) (c : FinPlace K) (L : Layout Plane X) (x : X → K) :
    KernelBound v c ground 1 L x (cap v c L x) := by
  refine ⟨Matrix.of fun i _ => x i, _, _,
    cold_pull v (Layout.local_fst _ _) (fun _ => rfl),
    fun i _ => c.place.le_abvMax (Set.finite_range x) i, ?_, rfl⟩
  ext; simp [Matrix.mulVec, dotProduct]

lemma free (M : Matrix X Y K) (h : (LX.prod LY).Pure (vec M))
    (hb : ∀ i j, c.abv (M i j) ≤ 1) (he : M *ᵥ y = x) :
    KernelBound v c LY y LX x 1 :=
  ⟨M, 1, 1, cold_pure v h, hb, he, (one_mul _).symm⟩

lemma pull {f : X → Y} (h : LX.Local LY f) (he : ∀ i, x i = y (f i)) :
    KernelBound v c LY y LX x 1 := by
  refine .free _ (policy_pure h) (fun i j => ?_) ((policy_apply _ _).trans (funext he).symm)
  by_cases b : f i = j <;> simp [policy,b]

omit [Nonempty X] [Nonempty Y] in
lemma all (hy : y ≠ 0) : ∃ d, KernelBound v c LY y LX x d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let M := Matrix.of fun j k => if k = i then x j / y i else 0
  refine ⟨_, M, _, _, le_rfl, fun j k => c.place.le_abvMax (Set.finite_range (vec M)) (j,k),
    ?_, rfl⟩
  ext; simp [Matrix.mulVec, dotProduct, M, div_mul_cancel₀ _ hi]

lemma right {Z : Type} [Fintype Z] [Nonempty Z] (D : KernelBound v c LY y LX x d)
    (L : Layout Plane Z) (z : Z → K) :
    KernelBound v c (LY.prod L) (tmul y z) (LX.prod L) (tmul x z) d := by
  obtain ⟨M, a, b, hc, hb, rfl, rfl⟩ := D
  refine ⟨M ⊗ₖ 1, a, b, (cold_right v LX LY L _).trans hc, fun i j => ?_, ?_, rfl⟩
  · simp only [Matrix.kroneckerMap_apply,Matrix.one_apply]
    split
    · rw [mul_one]; exact hb ..
    · rw [mul_zero,map_zero]
      exact (c.abv.nonneg _).trans (hb i.1 j.1)
  · funext ⟨j,k⟩
    simp [Matrix.mulVec, dotProduct, tmul, Matrix.one_apply, Fintype.sum_prod_type,
      Finset.sum_mul, mul_assoc]

lemma translate (D : KernelBound v c LY y LX x d) (h : Stable v) (z : Plane) :
    KernelBound v c (LY.map (z + ·)) y (LX.map (z + ·)) x d := by
  obtain ⟨M, a, b, hc, hb, e, rfl⟩ := D
  refine ⟨M,a,b, ?_, hb, e, rfl⟩
  rw [← Layout.map_prod,cold,h]
  exact hc

end KernelBound

@[mk_iff]
structure IsCoefficientWeight (v : Profile) (c : FinPlace K) (p : PlaneTensor K → ℝ) : Prop where
  nn (s : _) : 0 ≤ p s
  zero : p 0 = 0
  one : p 1 = 1
  mul (s r : _) : p (s*r) = p s * p r
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : KernelBound v c L x N y d) :
    p (planeTensor N y) ≤ d * p (planeTensor L x)

abbrev CoefficientWeight (v : Profile) (c : FinPlace K) := {p // IsCoefficientWeight v c p}

namespace CoefficientWeight

variable (P : CoefficientWeight v c)

def hom : PlaneTensor K →*₀ ℝ where
  toFun := P.val
  map_one' := P.property.one
  map_mul' := P.property.mul
  map_zero' := P.property.zero

def ρ [Finite X] (L : Layout Plane X) (x : X → K) := P.hom (planeTensor L x)
def log [Finite X] (L : Layout Plane X) (x : X → K) := Real.log (P.ρ L x)

lemma pay [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x y d} (h : KernelBound v c LX x LY y d) :
    P.ρ LY y ≤ d * P.ρ LX x := P.property.pay h

@[simp] lemma unit : P.ρ ground 1 = 1 := P.property.one

lemma upper [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L x ≤ cap v c L x := by simpa using P.pay (.upper v c L x)

section

variable [Finite X] [Finite Y] (L : Layout Plane X)

lemma nn (x) : 0 ≤ P.ρ L x := P.property.nn _

@[simp] lemma zero : P.ρ L 0 = 0 := by rw [ρ, planeTensor_zero.mpr rfl, map_zero]

lemma pos {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  let : Nonempty X := (Function.ne_iff.mp hx).nonempty
  let := Fintype.ofFinite X
  obtain ⟨d,h⟩ : ∃ d, KernelBound v c L x ground 1 d := KernelBound.all hx
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (P.pay h)) h.nn

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma mul (N : Layout Plane Y) (x y) :
    P.ρ (L.prod N) (tmul x y) = P.ρ L x * P.ρ N y :=
  P.property.mul (planeTensor L x) (planeTensor N y)

lemma log_mul (N : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod N) (tmul x y) = P.log L x + P.log N y := by
  unfold log
  rw [mul, Real.log_mul (P.pos _ hx).ne' (P.pos _ hy).ne']

lemma pow (x) (n : ℕ) : P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  rw [ρ, planeTensor_pow, map_pow]
  rfl

end

section

variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (L : ∀ i, Layout Plane (A i))

lemma prod (x) : P.ρ (Layout.pi L) (tpi x) = ∏ i, P.ρ (L i) (x i) := by
  rw [ρ, planeTensor_prod, map_prod]
  rfl

lemma log_prod {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [prod, Real.log_prod (fun i _ => (P.pos _ (hx i)).ne')]

end

lemma continuous_ρ [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : CoefficientWeight v c => P.ρ L x) :=
  (continuous_apply _).comp continuous_subtype_val

lemma continuous_log [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : CoefficientWeight v c => P.log L x) := by
  by_cases hx : x = 0
  · simp [hx,log,continuous_const]
  · exact (continuous_ρ ..).log fun P => (P.pos L hx).ne'

instance : CompactSpace (CoefficientWeight v c) := by
  have hc : IsClosed {p | IsCoefficientWeight v c p} := by
    simp only [isCoefficientWeight_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    all_goals
      repeat' refine isClosed_iInter fun _ => ?_
      first | apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
  have h (s : PlaneTensor K) : ∃ C, ∀ p, IsCoefficientWeight v c p → p s ≤ C := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => (show CoefficientWeight v c from ⟨p,hp⟩).upper L x⟩
  choose C hC using h
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hc
    (show _ ⊆ Set.Icc 0 C from fun p hp => ⟨hp.nn, fun s => hC s p hp⟩))

def shift (h : Stable v) (z : Plane) : CoefficientWeight v c :=
  let f := Obj.map (K := K) (z + ·)
  ⟨P.val ∘ f, {
    nn := fun _ => P.property.nn _
    zero := by rw [Function.comp_apply, map_zero, P.property.zero]
    one := by rw [Function.comp_apply, map_one, P.property.one]
    mul := by intro s r; simp only [Function.comp_apply,map_mul,P.property.mul]
    pay := fun D => P.pay (D.translate h z)
  }⟩

lemma shift_ρ [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).ρ L x = P.ρ (L.map (z + ·)) x := rfl

lemma shift_log [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).log L x = P.log (L.map (z + ·)) x := rfl

lemma shift_zero (h : Stable v) : P.shift h 0 = P := by
  apply Subtype.ext
  funext s
  exact congrArg P.val (show Obj.map (0 + ·) s = s by simp only [zero_add]; exact Obj.map_id s)

lemma shift_add (h : Stable v) (z y : Plane) :
    P.shift h (z + y) = (P.shift h y).shift h z := by
  apply Subtype.ext
  funext s
  refine congrArg P.val (show Obj.map (z + y + ·) s = Obj.map (y + ·) (Obj.map (z + ·) s)
    from ?_)
  rw [Obj.map_map, add_comm z y]
  simp [add_assoc,Function.comp_def]

end CoefficientWeight

namespace CoefficientWeight

def Plus (P : CoefficientWeight v c) (w : ℝ) [Finite X] (L : Layout Plane X) : Prop :=
  ∀ x y, P.ρ L (x+y) ^ w⁻¹ ≤ P.ρ L x ^ w⁻¹ + P.ρ L y ^ w⁻¹

lemma Plus.sum {P : CoefficientWeight v c} [Finite X] (hw : 0 < w)
    (h : P.Plus w LX) [Fintype I] (x : I → X → K) :
    P.ρ LX (∑ i, x i) ^ w⁻¹ ≤ ∑ i, P.ρ LX (x i) ^ w⁻¹ := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp [Real.zero_rpow (inv_pos.mpr hw).ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ _).trans (add_le_add le_rfl ih)

def HasUniformTriangleBound (P : CoefficientWeight v c) (w : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), P.Plus w L

def HasTriangleBound (P : CoefficientWeight v c) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {s : Finset Plane}
    {u : ℝ}, 0 < u → width s ≤ u → L.supp ⊆ s → P.Plus u L

lemma isClosed_hasTriangleBound (v : Profile) (c : FinPlace K) :
    IsClosed {P : CoefficientWeight v c | P.HasTriangleBound} := by
  simp only [HasTriangleBound,Plus,Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  rename_i X _ _ L s u hu _ _ x y
  have con (z) := (continuous_ρ (v := v) (c := c) L z).rpow_const
    (fun _ => Or.inr (inv_pos.mpr hu).le)
  exact isClosed_le (con _) ((con _).add (con _))

instance : CompactSpace {P : CoefficientWeight v c // P.HasTriangleBound} :=
  isCompact_iff_compactSpace.mp (isClosed_hasTriangleBound ..).isCompact

lemma HasTriangleBound.shift {P : CoefficientWeight v c} (h : P.HasTriangleBound) (hv : Stable v) (z : Plane) :
    (P.shift hv z).HasTriangleBound := by
  intro X _ _ L s u hu hu' hL x y
  simp only [shift_ρ]
  refine h hu (s := s.image (z + ·)) (by rwa [width_shift]) ?_ _ _
  rw [Layout.supp_map,Finset.coe_image]
  exact Set.image_mono hL

end CoefficientWeight

/-! ### Sharpening sums

Further adaptation from Words and Sharpen.
-/

namespace CoefficientWeight
open ThermalPrice.LocalPrice (word row expansion word_equiv)
variable (P : CoefficientWeight v c)
section
variable {n : ℕ} [Fintype I] (L : Layout Plane X) [Finite X]

def pot (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, P.ρ (L.pow n) (word x g.val) ^ u⁻¹

def charge (x : I → X → K) (u : ℝ) (f : Fin n → I) :=
  P.ρ (L.pow n) (word x f) * (Fintype.card (Profile.fiber f) : ℝ) ^ u

lemma pot_nn (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) : 0 ≤ P.pot L x u a :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _

lemma charge_nn (x : I → X → K) (u : ℝ) (f : Fin n → I) : 0 ≤ P.charge L x u f :=
  mul_nonneg (P.nn ..) (by positivity)

lemma pot_charge (x : I → X → K) (hu : 0 < u) (f : Fin n → I) :
    P.pot L x u (wordType f) = P.charge L x u f ^ u⁻¹ := by
  rw [charge, Real.mul_rpow (P.nn ..) (by positivity),
    Real.rpow_rpow_inv (by positivity) hu.ne', mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  unfold pot
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨e,hl,h⟩ := word_equiv L x g.property.symm
  unfold ρ
  rw [planeTensor_equiv e hl h]

lemma pool (x : I → X → K) (u : ℝ) (n : ℕ) :
    (∑ i, P.ρ L (x i) ^ u⁻¹) ^ n = ∑ a : I → Fin (n+1), P.pot L x u a := by
  unfold pot
  rw [Fintype.sum_fiberwise wordType (fun f => P.ρ (L.pow n) (word x f) ^ u⁻¹)]
  have h (f : Fin n → I) :
      ∏ j, P.ρ L (x (f j)) ^ u⁻¹ = P.ρ (L.pow n) (word x f) ^ u⁻¹ := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => P.nn ..)]
    exact congrArg (· ^ u⁻¹) (P.prod _ _).symm
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm),
    ← Fintype.prod_sum (fun (_ : Fin n) i => P.ρ L (x i) ^ u⁻¹)]
  simp

lemma low (x : I → X → K) (hu : 0 < u)
    (h : ∀ n (f : Fin n → I), P.charge L x u f ≤ P.ρ L (∑ i, x i) ^ n) :
    ∑ i, P.ρ L (x i) ^ u⁻¹ ≤ P.ρ L (∑ i, x i) ^ u⁻¹ := by
  have hn := Real.rpow_nonneg (P.nn L (∑ i, x i)) u⁻¹
  refine Profile.le_of_slow I hn zero_le_one fun n => ?_
  rw [pool, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [pot,Fintype.sum_empty]
    exact pow_nonneg hn _
  · rw [pot_charge _ _ _ hu,Profile.pow_rpow_comm (P.nn ..)]
    exact Real.rpow_le_rpow (P.charge_nn ..) (h n f) (by positivity)

lemma high (x : I → X → K) (hu : 0 < u) (hw : 0 < w)
    (hp : ∀ n, P.Plus w (L.pow n))
    (h : ∀ n (f : Fin n → I),
      P.ρ (L.pow n) (row x (wordType f)) ≤ P.charge L x u f) :
    P.ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ := by
  have exp : u⁻¹ * (u/w) = w⁻¹ := by field_simp
  have hn : 0 ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (P.nn ..) _) hn (div_pos hu hw),
    ← Real.rpow_mul (P.nn ..), exp]
  refine Profile.le_of_slow I (Real.rpow_nonneg hn _) zero_le_one fun n => ?_
  rw [Profile.pow_rpow_comm (P.nn ..), ← pow, expansion,
    one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Plus.sum hw (hp n) _).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [row,Fintype.sum_empty,P.zero,Real.zero_rpow (inv_pos.mpr hw).ne']
    positivity
  · rw [Profile.pow_rpow_comm hn, pool]
    refine (Real.rpow_le_rpow (P.nn ..) (h n f) (by positivity)).trans ?_
    rw [← exp,Real.rpow_mul (P.charge_nn ..), ← pot_charge _ _ _ hu]
    exact Real.rpow_le_rpow (P.pot_nn ..) (Finset.single_le_sum
      (fun a _ => P.pot_nn L x u a) (Finset.mem_univ (wordType f))) (by positivity)

end
section
variable [Fintype I] [Nonempty I] [Fintype X]

lemma shuffle [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (hu : width s ≤ u)
    (x : X → K) (y : I → X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, y i j = x (e j)) :
    P.ρ LX (∑ i, y i) ≤ P.ρ LX x * (Fintype.card I : ℝ) ^ u := by
  choose e hl he using h
  let M (i) := policy K (e i)

  have hc : cold v (LX.prod LX) (vec (∑ i, M i)) ≤ (Fintype.card I : ℝ) ^ width s := by
    rw [show vec (∑ i, M i) = ∑ i, vec (M i) by ext; simp [vec, Matrix.sum_apply]]
    exact cold_blend hv ((LX.supp_prod _).trans (Set.union_subset hL hL)) _
      (fun i => cold_pure v (policy_pure (hl i)))
  have ok : (∑ i, M i) *ᵥ x = ∑ i, y i := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun i _ =>
      (policy_apply _ _).trans (funext (he i)).symm
  have hb j k : c.abv ((∑ i, M i) j k) ≤ 1 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_induction _ (fun x => c.abv x ≤ 1)
      (fun _ _ ha hb => (c.isNonarchimedean ..).trans (max_le ha hb)) (by simp)
      (fun i _ => ?_)
    by_cases h : (e i) j = k <;> simp [M,policy,h]
  refine (P.pay ⟨_,_,_,hc,hb,ok,rfl⟩).trans ?_
  rw [mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos) hu)
    (P.nn ..)

end

lemma sharpen (hv : v.Tight) (hw : 0 < w) (h : P.HasUniformTriangleBound w) : P.HasTriangleBound := by
  intro A _ _ L s u hu hu' hL x y
  let := Fintype.ofFinite A
  have high := P.high L ![x,y] hu hw (fun n => h (L.pow n))
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at high
  refine high fun n f => ?_
  let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  exact P.shuffle hv ((L.supp_pow _).trans hL) hu' (word ![x,y] f)
    (fun g : Profile.fiber f => word ![x,y] g.val)
    (fun g => word_equiv _ _ g.property.symm)

end CoefficientWeight

namespace CoefficientWeight
variable (P : CoefficientWeight v c)
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma pull {f : X → Y} (h : LX.Local LY f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  simpa using P.pay (.pull (x := y ∘ f) h (fun _ => rfl))

lemma ceiling (L : Layout Plane X) {x : X → K} {b : ℝ} (h : ∀ i, c.abv (x i) ≤ b) :
    P.ρ L x ≤ cold v L x * b := by
  have b0 := (c.abv.nonneg _).trans (h (Classical.arbitrary X))
  cases nonempty_fintype X
  exact (P.upper ..).trans
    (mul_le_mul_of_nonneg_left (Place.abvMax_le _ b0 h) (cold_nn ..))

lemma sturdy (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    P.log L x ≤ frost v L x := by
  rw [← Real.exp_le_exp,exp_log _ _ hx.ne,exp_frost _ _ hx.ne]
  simpa using P.ceiling L (fun i => (FinPlace.isIntegral_iff _).mp (hx.int i) c)

omit [Nonempty X] [Nonempty Y] in
lemma log_le {x : X → K} {y : Y → K} (hx : x ≠ 0) (hy : y ≠ 0)
    {a} (h : P.ρ LX x ≤ Real.exp a * P.ρ LY y) :
    P.log LX x ≤ a + P.log LY y := by
  rwa [← Real.exp_le_exp,exp_log _ _ hx,Real.exp_add,exp_log _ _ hy]

end CoefficientWeight

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
