module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Align
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux
import OAI.NumberTheory.Transcendence.MumfordTate.F.UnramModel
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Paired trace lemma

Core estimate for the sheet gauge in paper 1 §F.8. Use a Kummer
change t=z^e to split the generic cover at the cusp, obtaining
branches xᵢ. Pair two elements of the cover by
  ∑ xᵢ(a) twist(xᵢ(b))

where the twist applies a Frobenius lift to coefficients and substitutes
z^p (so aligns a branch over t with one over t^p). Then the result is
the Kummer expansion of a slope series.

For this, descend to the good model. For b in the model, we can match
the twists by approximants from the model in every precision; taking
a projective-module trace gives a function on the punctured line.
Run the argument at the other punctures to obtain slope control.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open LaurentSeries

open scoped TensorProduct

namespace Sol

variable {R S A I : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

variable {σ : R →+* S} {x : I → Sol σ A}

lemma IsSplitting.lift_coeff (h : IsSplitting x) (c : A →ₗ[R] R) :
    ∃ g : (I → S) →ₗ[S] S, ∀ a, g (evalMap x a) = σ (c a) := by
  let := σ.toAlgebra
  have hs : IsChange (algebraMap R S) (evalMap x) := h
  refine ⟨(((Algebra.linearMap R S).comp c).liftBaseChange S).comp
    hs.tensorEquiv.symm.toLinearMap, fun a => ?_⟩
  rw [LinearMap.comp_apply, show evalMap x a = hs.tensorEquiv (1 ⊗ₜ[R] a) by simp]
  change LinearMap.liftBaseChange S _ (hs.tensorEquiv.symm _) = _
  rw [AlgEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

lemma sum_basis_single [Fintype I] [DecidableEq I] (y : I → S) :
    (∑ i, y i • (Pi.single i 1 : I → S)) = y := by
  simpa using (Pi.basisFun S I).sum_repr y

variable (R A) in
lemma dual_family [Module.Finite R A] [Algebra.Etale R A] :
    ∃ (n : ℕ) (b : Fin n → A) (c : Fin n → A →ₗ[R] R), ∀ a : A, ∑ j, c j a • b j = a := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  have : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, l, hl⟩ := Module.Finite.exists_fin' R A
  obtain ⟨k, hk⟩ := Module.projective_lifting_property l LinearMap.id hl
  refine ⟨n, fun j => l (Pi.single j 1), fun j => (LinearMap.proj j).comp k, fun a => ?_⟩
  change ∑ j, k a j • l _ = _
  simp_rw [← _root_.map_smul, ← map_sum, sum_basis_single]
  exact DFunLike.congr_fun hk a

def ReadsSum (τ : A → R) : Prop :=
  ∀ {S I : Type} [CommRing S] [Fintype I]
    {σ : R →+* S} {x : I → Sol σ A}, IsSplitting x → ∀ a, ∑ i, x i a = σ (τ a)

variable (R A) in
/-- A trace functional computing sums after any change of base
that splits a finite étale algebra. (No freeness assumption.) -/
theorem exists_readsSum [Module.Finite R A] [Algebra.Etale R A] :
    ∃ τ : A → R, ReadsSum τ := by
  classical
  obtain ⟨n, b, c, hbc⟩ := dual_family R A
  refine ⟨fun a => ∑ j, c j (a * b j), ?_⟩
  intro S I _ _ σ x h a
  choose g hg using fun j => h.lift_coeff (c j)
  have hid (y : I → S) (i : I) :
      ∑ j, g j y * x i (b j) = y i := by
    induction y using h.isChange.induction with
    | smul s a =>
      rw [Pi.smul_apply, evalMap_apply, smul_eq_mul]
      simp only [_root_.map_smul, hg, smul_eq_mul, mul_assoc, ← Sol.map_smul,
        ← Finset.mul_sum, ← map_sum, hbc]
    | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv, Pi.add_apply]
  have hdiag j : σ (c j (a * b j)) =
      ∑ i, x i a * (g j (Pi.single i 1) * x i (b j)) := by
    rw [← hg, ← sum_basis_single (evalMap x _), map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [_root_.map_smul, evalMap_apply, map_mul, smul_eq_mul, mul_assoc, mul_comm (x i (b j))]
  rw [map_sum]
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hid, Pi.single_eq_same, mul_one]

lemma split_of_equiv [Algebra R S] (e : S ⊗[R] A ≃ₐ[S] (I → S)) :
    ∃ x : I → Sol (algebraMap R S) A, IsSplitting x := by
  have h := (IsChange.ofEquiv e).comp (IsChange.tensor R S A)
  let f := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  exact ⟨fun i => ⟨(Pi.evalRingHom (fun _ => S) i).comp f,
    fun r => congrFun (h.commutes r) i⟩, h⟩

end Sol

namespace MumfordTate.F

open L Arith.Local

/-- Split after an expansion. -/
lemma split_expand {K R : Type} [Field K] [CharZero K] [IsAlgClosed K] [CommRing R]
    (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
    (σ : R →+* K⸨X⸩) :
    ∃ (e : ℕ+) (n : ℕ) (x : Fin n → Sol ((expand e).toRingHom.comp σ) A),
      Sol.IsSplitting x := by
  obtain ⟨e, h⟩ := Puiseux.splits_tensor A σ
  let := ((expand e).toRingHom.comp σ).toAlgebra
  obtain ⟨n, ⟨l⟩⟩ := h
  exact ⟨e, n, Sol.split_of_equiv l⟩

variable {p : ℕ} [Fact p.Prime] {g : GQp p}

local notation "K" => ℂ_[p]
local notation "V" => Integers p

lemma expand_include (e : ℕ+) (x : V⸨X⸩) :
    includeLS p (expand e x) = expand e (includeLS p x) :=
  mapHom_expand ..

section

variable {R A I : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Algebra.Etale R A] {τ : A → R} [Fintype I]

lemma split_integral (ht : Sol.ReadsSum τ)
    (σ : R →+* V⸨X⸩) (φ : R →+* K⸨X⸩)
    (hs : (includeLS p).comp σ = φ)
    (x : I → Sol φ A) (hx : Sol.IsSplitting x) :
    ∃ y : I → Sol σ A,
      (∀ i a, includeLS p (y i a) = x i a) ∧
      ∀ a, σ (τ a) = ∑ i, y i a := by
  subst φ
  choose y hy using integral_branches σ x 1 (fun a => by
    rw [ht hx]
    exact gaussLE_includeLS (σ (τ a)))
  refine ⟨y, hy, fun a => includeLS_injective ?_⟩
  simp only [map_sum, hy, ht hx, RingHom.comp_apply]

lemma split_integral_expand [Module.Finite R A] (ht : Sol.ReadsSum τ)
    (σ : R →+* V⸨X⸩) :
    ∃ (e : ℕ+) (n : ℕ) (y : Fin n → Sol ((expand e).toRingHom.comp σ) A),
      ∀ a, expand e (σ (τ a)) = ∑ i, y i a := by
  obtain ⟨e, n, x, hx⟩ := split_expand A ((includeLS p).comp σ)
  obtain ⟨y, _, hy⟩ := split_integral ht ((expand e).toRingHom.comp σ) _
    (RingHom.ext (fun a => expand_include ..)) x hx
  exact ⟨e, n, y, hy⟩

end

section Model

open HahnSeries

variable {B : Base} {O : Subring ℚ} {A : Type} [CommRing A]
  [Algebra (B.Coord O) A] [Algebra.Etale (B.Coord O) A] [Module.Finite (B.Coord O) A]
  {τ : A → B.Coord O} {b : A} {s : ℕ → A}

lemma budget_node (D : B.Boundary V) (hg : IsGeoFrob g p)
    (ht : Sol.ReadsSum τ) (a : A) (hs : Represents B O g s b)
    (σ : B.Coord O →+* V⸨X⸩)
    (hσ : σ (B.t O) = infinity V ∨ ∃ i, σ (B.t O) = Base.near (D.root i)) :
    ∃ c : ℕ, ∀ d ≥ c, ∀ n : ℕ,
      HasOrder (reduceLS p n (σ (τ (a * s n)))) (-(d + 2*p*n : ℕ) : ℤ) := by
  obtain ⟨e, r, y, hy⟩ := split_integral_expand ht σ
  have ho (j) (n : ℕ) : HasOrder (reduceLS p n (y j (s n)))
      ((twist g (y j b)).order - n * (p * (e : ℤ))) := by
    have htj : (y j).toRingHom (var B O A) = expand e (σ (B.t O)) := (y j).commutes _
    rcases hσ with hi | ⟨i, hi⟩
    · rw [hi, infinity, expand_single] at htj
      rw [show reduceLS p n (y j (s n)) = _ from hs.monomial _ _ htj n]
      exact ((hasOrder_order _).mapHom _).mono (sub_le_self _ (by positivity))
    · apply hs.root hg D i e (y j).toRingHom
      rw [htj, hi, Base.near_eq, map_add,
          show algebraMap V _ (D.root i) = C (D.root i) by rfl, expand_C,
          Base.param, expand_single, mul_one]
  let cost j := (-( (y j a).order + (twist g (y j b)).order)).toNat
  refine ⟨Finset.univ.sup cost, fun d hd n => ?_⟩
  rw [← hasOrder_expand_iff e, reduceLS, ← mapHom_expand, hy, map_sum]
  refine hasOrder_sum (fun j _ => ?_)
  rw [map_mul, map_mul]
  apply (((hasOrder_order _).mapHom _).mul (ho j n)).mono
  have hc : cost j ≤ d := (Finset.le_sup (f := cost) (Finset.mem_univ j)).trans hd
  have hd' : (d : ℤ) ≤ e*d := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast e.property)
  push_cast
  rw [mul_neg, mul_add,
      show (e : ℤ) * (2*p*n) = 2*(n*(p*e : ℤ)) by ring]
  have : 0 ≤ n * (p*(e : ℤ)) := by positivity
  unfold cost at hc
  omega

/-- The Kummer-expanded slope algebra. -/
def good (B : Base) (p : ℕ) [Fact p.Prime] (e : ℕ+) :
    Subalgebra ℂ_[p] ℂ_[p]⸨X⸩ :=
  (Deep.slopeAlgebra (B.QOver ℂ_[p])).map (expand e)

lemma mem_good {e : ℕ+} (D : B.Boundary V)
    (x : V⸨X⸩) (c : ℕ)
    (h : ∀ n, ∃ w : B.Coord (Red p n),
      expand e (B.atCusp _ w) = reduceLS p n x ∧
      (D.map (ModPower.mk p n)).Budget w (c + 2 * p * n)) :
    includeLS p x ∈ good B p e := by
  obtain ⟨z, rfl⟩ : x ∈ Set.range (expand e) := by
    refine (mem_range_expand e).mpr (fun i hi => ModPower.ext p (fun n => ?_))
    rw [map_zero, ← coeff_mapHom, ← reduceLS]
    obtain ⟨w, hw, _⟩ := h n
    rw [← hw]
    exact coeff_expand_of_not_dvd _ _ hi
  refine ⟨includeLS p z, slope_of_budget B z D c (fun n => ?_),
    (expand_include ..).symm⟩
  obtain ⟨w, hw, hb⟩ := h n
  exact ⟨w, expand_injective e (hw.trans (mapHom_expand ..)), hb⟩

lemma pair_model (D : B.Boundary V) (hg : IsGeoFrob g p)
    (o : O →+* V) {e : ℕ+} {φ : B.Coord O →+* K⸨X⸩}
    {I : Type} [Fintype I] {x : I → Sol φ A}
    (hp : φ (B.t O) = single (e : ℤ) 1) (hx : Sol.IsSplitting x)
    (a b : A) :
    ∑ i, x i a * twist g (x i b) ∈ good B p e := by
  let σ := (expand e).toRingHom.comp ((B.atCusp V).comp (B.map o))
  have ht : σ (B.t O) = single (e : ℤ) 1 := by
    change expand e (B.atCusp _ (B.map o _)) = _
    rw [B.map_t, B.atCusp_t, Base.param, expand_single, mul_one]
  have hσ : (includeLS p).comp σ = φ := by
    refine coord_ext ?_
    rw [RingHom.comp_apply, ht, includeLS, mapHom_single, map_one, hp]
  obtain ⟨τ, hτ⟩ := Sol.exists_readsSum (B.Coord O) A
  obtain ⟨y, hy, hyτ⟩ := split_integral hτ σ φ hσ x hx
  let r := ∑ i, y i a * twist g (y i b)
  have hr : includeLS p r = ∑ i, x i a * twist g (x i b) := by
    simp only [r, map_sum, map_mul, twist_include, hy]
  obtain ⟨s, hs⟩ := represents_exists B O hg b
  obtain ⟨c, hc⟩ := budget_node D hg hτ a hs (D.atInfinity.comp (B.map o))
    (.inl (by rw [RingHom.comp_apply, B.map_t, D.atInfinity_t]))
  choose d hd using fun i => budget_node D hg hτ a hs ((D.atRoot i).comp (B.map o))
    (.inr ⟨i, by rw [RingHom.comp_apply, B.map_t, D.atRoot_t]⟩)
  rw [← hr]
  refine mem_good D r (max c (Finset.univ.sup d)) (fun n => ?_)
  refine ⟨B.map (ModPower.mk p n) (B.map o (τ (a * s n))), ?_, ⟨fun i => ?_, ?_⟩⟩
  · rw [← B.atCusp_map, ← mapHom_expand]
    change reduceLS p n (σ _) = _
    rw [hyτ]
    unfold r
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_mul, map_mul]
    exact congrArg _ (hs.monomial (y i).toRingHom _ (((y i).commutes _).trans ht) n)
  · rw [← D.atRoot_map]
    exact hd i _ ((Finset.le_sup (f := d) (Finset.mem_univ i)).trans (le_max_right ..)) _
  · rw [← D.atInfinity_map]
    exact hc _ (le_max_left ..) _

end Model

open SlopeAux HahnSeries Curves

variable {B : Base} {e : ℕ+}

lemma good_line {φ : B.line.R →+* K⸨X⸩} {k : ℕ} (hk : k = 1 ∨ k = p)
    (h : φ B.line.t = single (e : ℤ) 1 ^ k)
    (r : B.line.R) : φ r ∈ good B p e := by
  let l := sendLine B _ (ordinary_T_pow B p hk)
  refine ⟨(l r).val, (l r).property,
    line_ext B.line ((expand e).toRingHom.comp
      ((Deep.slopeAlgebra _).val.toRingHom.comp l)) φ ?_ r⟩
  change expand e (sendLine B _ (ordinary_T_pow B p hk) B.line.t).val = _
  rw [h, sendLine_t]
  change expand e (single 1 1 ^ k) = _
  rw [map_pow, expand_single, mul_one]

lemma good_twist_line (g : GQp p) {φ : B.line.R →+* K⸨X⸩}
    (h : φ B.line.t = single (e : ℤ) 1)
    (r : B.line.R) : twist g (φ r) ∈ good B p e := by
  rw [← RingHom.comp_apply]
  refine good_line (φ := (twist g).comp φ) (.inr rfl) ?_ r
  rw [RingHom.comp_apply, h, twist_single, single_pow, smul_one, nsmul_eq_mul, one_pow]

theorem GoodModel.pair {A : Cover B.line} (hm : GoodModel B A p)
    (D : B.Boundary V) (hg : IsGeoFrob g p)
    {φ : B.line.R →+* K⸨X⸩} (hp : φ B.line.t = single (e : ℤ) 1)
    {I : Type} [Fintype I] {x : I → Sol φ A} (hx : Sol.IsSplitting x)
    (a b : A) :
    ∑ i, x i a * twist g (x i b) ∈ good B p e := by
  obtain ⟨O, hO, S, _, _, _, _, ⟨E⟩⟩ := hm
  let σ := algebraMap (B.Coord O) B.line.R
  let f := E.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hf : IsChange σ f := (IsChange.ofEquiv E).comp (IsChange.tensor (B.Coord O) B.line.R S)
  let y : I → Sol (φ.comp σ) S := fun i =>
    ⟨(x i).toRingHom.comp f, fun r =>
      (congrArg (x i) (hf.commutes r)).trans ((x i).commutes _)⟩
  have hy : Sol.IsSplitting y := hx.isChange.comp hf
  have hσ : (φ.comp σ) (B.t O) = single (e : ℤ) 1 :=
    (congrArg φ (algebraMap_coord_t ..)).trans hp
  let o := (algebraMap ℤ_[p] V).comp (coeffMap O hO)
  induction a using hf.induction with
  | add a a' h h' =>
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      exact add_mem h h'
  | smul r a =>
      simp only [Sol.map_smul, mul_assoc, ← Finset.mul_sum]
      refine mul_mem (good_line (.inl rfl) (hp.trans (pow_one _).symm) r) ?_
      induction b using hf.induction with
      | add b b' h h' =>
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        exact add_mem h h'
      | smul r b =>
        simp only [Sol.map_smul, map_mul,
          mul_left_comm _ (twist g (φ r)), ← Finset.mul_sum]
        refine mul_mem (good_twist_line g hp r) ?_
        exact pair_model D hg o hσ hy a b

/-! ## Matrix form -/

open Module
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

lemma frame_eigen {R A S : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] {σ : R →+* S} (x : I → Sol σ A) (b : Basis I R A)
    (E : Matrix I I S) (hE : ∀ i j, E i j = x i (b j)) (a : A) :
    E * (Algebra.leftMulMatrix b a).map σ =
      Matrix.diagonal (fun i => x i a) * E := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [hE, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm _ (σ _),
    ← Sol.map_smul, ← map_sum, b.sum_repr, map_mul]

lemma slope_descent {W : GL I K⸨X⸩}
    (h : ∀ i j, W.val i j ∈ good B p e)
    (h' : ∀ i j, W⁻¹.val i j ∈ good B p e) :
    ∃ M : GL I K⸨X⸩, M.val.map (expand e) = W.val ∧
      (∀ i j, Deep.Slope (B.QOver K) (M.val i j)) ∧
      (∀ i j, Deep.Slope (B.QOver K) (M⁻¹.val i j)) := by
  have lift (U : Matrix I I K⸨X⸩) (hu : ∀ i j, U i j ∈ good B p e) :
      ∃ V₀ : Matrix I I K⸨X⸩, V₀.map (expand e) = U ∧
        ∀ i j, Deep.Slope (B.QOver K) (V₀ i j) := by
    choose u hu hs using fun i j => Subalgebra.mem_map.mp (hu i j)
    exact ⟨Matrix.of u, Matrix.ext hs, hu⟩
  obtain ⟨u, hu, hus⟩ := lift _ h
  obtain ⟨v, hv, hvs⟩ := lift _ h'
  refine ⟨⟨u, v, ?_, ?_⟩, hu, hus, hvs⟩ <;>
    apply Matrix.map_injective (expand_injective e) <;>
    simp only [Matrix.map_mul, hu, hv, Units.mul_inv, Units.inv_mul,
      Matrix.map_one _ (map_zero (expand e)) (map_one _)]

def pushCup (p : ℕ) [Fact p.Prime] : ℚ⸨X⸩ →+* ℂ_[p]⸨X⸩ :=
  mapHom (algebraMap ℚ ℂ_[p])

def frameCup (p : ℕ) [Fact p.Prime] (L : Line ℚ) (e : ℕ+) :
    L.R →+* ℂ_[p]⸨X⸩ :=
  ((expand e).toRingHom.comp (pushCup p)).comp (algebraMap L.R ℚ⸨X⸩)

variable {A : Cover B.line}

/-- A Frobenius gauge in a whole cover frame. Compatibility is
expressed at a Kummer expansion. -/
structure FrameGauge (b : Basis I B.line.R A) (g : GQp p) where
  mat : GL I K⸨X⸩
  slope (i j) : Deep.Slope (B.QOver K) (mat.val i j)
  slope_inv (i j) : Deep.Slope (B.QOver K) (mat⁻¹.val i j)
  e : ℕ+
  x : I → Sol (frameCup p B.line e) A
  E : GL I K⸨X⸩
  reads (i j) : E.val i j = x i (b j)
  compatible : E.val * mat.val.map (expand e) = E.val.map (twist g)

theorem GoodModel.frameGauge (hm : GoodModel B A p)
    (D : B.Boundary V) (hg : IsGeoFrob g p) (b : Basis I B.line.R A) :
    Nonempty (FrameGauge b g) := by
  obtain ⟨e, n, y, hy⟩ := split_expand A ((pushCup p).comp (algebraMap B.line.R ℚ⸨X⸩))
  let r : I ≃ Fin n := Fintype.equivOfCardEq (by rw [hy.card, finrank_eq_card_basis b])
  let x : I → Sol (frameCup p B.line e) A := fun i => y (r i)
  have hx : Sol.IsSplitting x := hy.reindex r
  have hp : frameCup p B.line e B.line.t = single (e : ℤ) 1 := by
    simp [frameCup, pushCup, Line.cusp_t]
  have hp := hm.pair D hg hp hx
  let E : GL I K⸨X⸩ := ⟨_, _, hx.matrix_mul (A.dual b), hx.mul_matrix (A.dual b)⟩
  let E' := Matrix.GeneralLinearGroup.map (twist g) E
  have hs (i j) : (E⁻¹ * E').val i j ∈ good B p e :=
    hp (A.traceDual b i) (b j)
  have hs' (i j) : (E⁻¹ * E')⁻¹.val i j ∈ good B p e := by
    rw [mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_apply]
    simp_rw [mul_comm _ (E.val _ _)]
    exact hp (b j) (A.traceDual b i)
  obtain ⟨M, hM, h, h'⟩ := slope_descent hs hs'
  refine ⟨⟨M, h, h', e, x, E, fun _ _ => rfl, ?_⟩⟩
  rw [hM, ← Units.val_mul, mul_inv_cancel_left]
  rfl

lemma pushCup_ps (x : PowerSeries ℚ) :
    pushCup p (ofPowerSeries ℤ ℚ x) = cuspCp p x :=
  mapHom_coe (algebraMap ℚ K) _

lemma twist_pushCup (x : ℚ⸨X⸩) :
    twist g (pushCup p x) = phi p (pushCup p x) := by
  change phi p (mapHom _ (mapHom _ x)) = phi p (mapHom _ x)
  rw [← mapHom_comp]
  congr 3
  exact Subsingleton.elim ..

namespace FrameGauge

variable {b : Basis I B.line.R A} (w : FrameGauge b g)

def branch (i : I) : Sol ((expand w.e).toRingHom.comp (pushCup p)) A.Cusp :=
  Sol.extendTensor (w.x i)

lemma reads_branch (i j : I) :
    w.E.val i j = w.branch i (b.baseChange ℚ⸨X⸩ j) := by
  erw [w.reads, branch, Basis.baseChange_apply, Sol.extendTensor_tmul, map_one, one_mul]
  rfl

/-- Compatibility with any idempotent at the cusp; no continuation
or convergence hypotheses are needed. -/
lemma read {a : A.Cusp} (ha : IsIdempotentElem a)
    {D : Matrix I I K⸨X⸩}
    (hd : D = (Cover.Cusp.mulMat b a).map (pushCup p)) :
    w.mat.val * D.map (phi p) = D * w.mat.val := by
  let z i := w.branch i a
  have hd₁ : w.E.val * D.map (expand w.e) = Matrix.diagonal z * w.E.val := by
    rw [hd]
    exact frame_eigen w.branch _ _ w.reads_branch a
  have hfixed : (Matrix.diagonal z).map (twist g) = Matrix.diagonal z := by
    rw [Matrix.diagonal_map (map_zero _)]
    refine congrArg _ (funext fun i => ?_)
    have : IsIdempotentElem (z i) := ha.map (w.branch i)
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp this with h | h <;> simp [h]
  have hd₂ : (D.map (phi p)).map (expand w.e) = (D.map (expand w.e)).map (twist g) := by
    ext i j : 2
    rw [hd]
    simp only [Matrix.map_apply, twist_expand, twist_pushCup]
  apply Matrix.map_injective (expand_injective w.e)
  apply (Units.mul_right_inj w.E).mp
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul,
    ← mul_assoc, w.compatible, hd₂, ← Matrix.map_mul, hd₁, Matrix.map_mul, hfixed]
  conv_rhs => rw [← mul_assoc, hd₁, mul_assoc, w.compatible]

open Matrix (diagonal)

section
variable {R R' : Type} [CommRing R] [CommRing R']

lemma mapEntries {U X Y : Matrix I I R}
    (h : SemiconjBy U X Y) (f : R →+* R') :
    SemiconjBy (U.map f) (X.map f) (Y.map f) :=
  h.map f.mapMatrix

lemma semiconj_diagonal [IsDomain R] {U : Matrix I I R} {x y : I → R} :
    SemiconjBy U (diagonal x) (diagonal y) ↔ ∀ i j, U i j ≠ 0 → y i = x j := by
  constructor
  · intro h i j hn
    have h' := Matrix.ext_iff.mpr h i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h'
    exact mul_right_cancel₀ hn h'.symm
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hn : U i j = 0
    · rw [hn, zero_mul, mul_zero]
    rw [h i j hn, mul_comm]

omit [Fintype I] [DecidableEq I] in
lemma map_rat (S : Matrix I I ℚ) {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (f₁ : ℚ →+* R₁) (f₂ : ℚ →+* R₂) (g₁ : R₁ →+* R) (g₂ : R₂ →+* R) :
    (S.map f₁).map g₁ = (S.map f₂).map g₂ := by
  change S.map (g₁.comp f₁) = S.map (g₂.comp f₂)
  rw [Subsingleton.elim (g₁.comp f₁) (g₂.comp f₂)]

end

/-- After diagonalizing a rational multiplication operator by a
constant matrix, the gauge takes blocks into blocks, with eigenvalue
twisted by the geometric Frobenius. -/
theorem support {k : Type} [Field k] [CharZero k] (κ : k →+* K)
    (S : Matrix I I ℚ) (a : A)
    (hs : S.map (algebraMap ℚ B.line.R) = Algebra.leftMulMatrix b a)
    (Q : GL I k) (η : I → k)
    (hq : SemiconjBy Q.val (diagonal η) (S.map (algebraMap ℚ k)))
    (i j : I) :
    let P := Matrix.GeneralLinearGroup.map (C.comp κ) Q
    (P⁻¹ * w.mat * P).val i j ≠ 0 → κ (η i) = g • κ (η j) := by
  intro P hp
  let α := (expand w.e).toRingHom.comp (C.comp κ)
  let Q' := Matrix.GeneralLinearGroup.map α Q
  let S' := (S.map (algebraMap ℚ k)).map α
  let z i := w.x i a
  let r i := α (η i)
  have hQ : SemiconjBy Q'.val (diagonal r) S' := by
    have h := mapEntries hq α
    rw [Matrix.diagonal_map (map_zero _)] at h
    exact h
  have hE : SemiconjBy w.E.val S' (diagonal z) := by
    unfold S'
    rw [map_rat S _ (algebraMap ℚ B.line.R) _ (frameCup p B.line w.e), hs]
    exact frame_eigen w.x _ _ w.reads a
  have ht : S'.map (twist g) = S' := by
    unfold S'
    rw [Matrix.map_map, ← RingHom.coe_comp]
    exact map_rat S (algebraMap ℚ k) (algebraMap ℚ k) ((twist g).comp α) α
  have hEt := mapEntries hE (twist g)
  rw [ht, Matrix.diagonal_map (map_zero _), ← w.compatible] at hEt
  have hEQ : SemiconjBy (w.E * Q').val (diagonal (twist g ∘ r)) (diagonal (twist g ∘ z)) :=
    semiconj_diagonal.mpr fun i j hn =>
      congrArg (twist g) (semiconj_diagonal.mp (hE.mul_left hQ) _ _ hn)
  have h := hEQ.units_inv_symm_left.mul_left (hEt.mul_left hQ)
  rw [mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc w.E⁻¹.val,
    ← mul_assoc w.E⁻¹.val, Units.inv_mul, one_mul] at h
  have eq :
      (P⁻¹ * w.mat * P).val.map (expand w.e) =
      Q'⁻¹.val * (w.mat.val.map (expand w.e) * Q'.val) := by
    rw [mul_assoc, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [← eq] at h
  have hi := semiconj_diagonal.mp h i j
    ((map_ne_zero_iff _ (expand_injective w.e)).mpr hp)
  change twist g (expand w.e (C _)) = expand w.e (C _) at hi
  rw [expand_C, expand_C, twist_C] at hi
  exact (inv_smul_eq_iff).mp (C.injective hi)

end FrameGauge
end MumfordTate.F
end OAI.NumberTheory.Transcendence
