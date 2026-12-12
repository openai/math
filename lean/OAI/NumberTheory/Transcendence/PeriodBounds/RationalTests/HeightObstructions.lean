module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Height
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlaceBound
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Archimedean
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
import all OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification

-- for Challenge.wins at an arbitrary base (not just an existentially chosen one)


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Rivet

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice HeightBound Arith OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open Filter
open scoped Classical BigOperators

section

variable {X : Type} [Fintype X] [Nonempty X]
variable {K : Subfield ℂ} [NumberField K] {v : Profile}

/-- A counterexample to the upgrade. -/
structure HeightSplit (v : Profile) (s : Finset (FinPlace K)) (L : Layout Plane X) (x : X → K)
    (a : (K →+* ℂ) → ℝ) (b : s → ℝ) (δ : ℝ) : Prop where
  tight : v.Tight
  coarse : ThermalPrice.Height K v
  sturdy : NonzeroIntegral x
  neg : (𝔼 σ, a σ) + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b < 0
  pos : 0 < δ
  arch (σ : K →+* ℂ) : ∃ᶠ n : ℕ in atTop, ∃ y,
    eu (σ ∘ (tpow x n - y)) ≤ Real.exp (n * a σ) ∧
    cold v (L.pow n) y ≤ Real.exp (n * (frost v L x - δ))
  fins : ∃ᶠ n : ℕ in atTop, ∀ w, ∃ y,
    FinitePlaceNormBound w.val (tpow x n - y) (n * b w) ∧
    cold v (L.pow n) y ≤ Real.exp (n * (frost v L x - δ))

/-- The upgrade principle. -/
def Upgrade : Prop :=
  ∀ {K : Subfield ℂ} [NumberField K]
    {X : Type} [Fintype X] [Nonempty X] {v}
    {s : Finset (FinPlace K)} {L : Layout Plane X} {x : X → K} {a b δ},
    HeightSplit v s L x a b δ → False

variable {δ : ℝ}

section

private def archPlace (σ : K →+* ℂ) : Place K :=
  .inf (NumberField.InfinitePlace.mk σ)

open Function

private lemma trim (a : Place K → ℝ) (ha : HasFiniteSupport a) :
    ∃ s : Finset (FinPlace K),
      (∑ᶠ w, w.weight * a w) = (𝔼 σ, a (archPlace σ)) + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum (fun w : s => a w.val.place) := by
  let f (w : Place K) := w.weight * a w
  have hf : HasFiniteSupport f := ha.mul_right Place.weight
  have hf' : HasFiniteSupport (fun w : Place K => if w.base = none then f w else 0) :=
    hf.subset fun w h => by
      by_cases h' : w.base = none
      · simpa [support,h'] using h
      · simp [support,h'] at h
  have h := Emb.expect_place none a
  change (𝔼 σ, a (archPlace σ)) = ∑ᶠ w, if w.base = none then f w else 0 at h
  have g : HasFiniteSupport (fun w : FinPlace K => f w.place) :=
    hf.comp_of_injective (g := Place.fin) (fun _ _ => Place.fin.inj)
  refine ⟨g.toFinset, ?_⟩
  rw [h,Place.finsum_split hf',Place.finsum_split hf]
  simp
  rw [finsum_eq_sum_of_support_subset (s := g.toFinset) _ (by
    exact g.coe_toFinset.symm.subset), ← Finset.sum_attach]
  rfl

private lemma wiped (win : Upgrade)
    (tight : v.Tight) (coarse : ThermalPrice.Height K v)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) (hδ : 0 < δ)
    (a : Place K → ℝ) (ha : HasFiniteSupport a)
    (neg : (∑ᶠ w, w.weight * a w) < 0)
    (split : ∃ᶠ n : ℕ in atTop, ∀ w, ∃ y,
      cold v (L.pow n) y ≤ Real.exp (n * (frost v L x - δ)) ∧
      F w (tpow x n - y) ≤ Real.exp (n * a w)) :
    False := by
  obtain ⟨d,hd,hx'⟩ := TensorHeight.clear x
  let b (w : Place K) := Real.log (w.abv d)
  have hb : HasFiniteSupport b := Place.hasFiniteSupport_log d
  obtain ⟨s,hs⟩ := trim (fun w => b w + a w) (hb.add ha)
  have ice : frost v L (d • x) = frost v L x :=
    congrArg Real.log (le_antisymm (cold_smul v L d x) (by simpa [hd] using cold_smul v L d⁻¹ (d • x)))
  have eq (n : ℕ) y :
      tpow (d • x) n - d^n • y = d^n • (tpow x n - y) := by
    ext; simp [tpow,mul_sub,Finset.prod_mul_distrib]
  have scale (n : ℕ) w :
      Real.exp (n * (b+a) w) = w.abv d ^ n * Real.exp (n * a w) := by
    rw [Pi.add_apply,mul_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log (w.abv.pos hd)]
  refine win (s := s) (L := L) (x := d • x)
    (a := fun σ => (b+a) (archPlace σ)) (b := fun w => (b+a) w.val.place)
    ⟨tight, coarse, ⟨smul_ne_zero hd hx, hx'⟩, ?_, hδ, ?_, ?_⟩
  · refine hs.ge.trans_lt ?_
    simp_rw [mul_add]
    rw [finsum_add_distrib] <;> [skip; exact hb.mul_right Place.weight; exact ha.mul_right Place.weight]
    simpa [b, Place.product_formula] using neg
  · intro σ
    refine split.mono fun n h => ?_
    obtain ⟨y,hc,hf⟩ := h (archPlace σ)
    rw [ice]
    refine ⟨d^n • y, ?_, (cold_smul ..).trans hc⟩
    rw [eq,scale,show σ ∘ (d^n • (tpow x n - y)) =
      (σ d)^n • (σ ∘ (tpow x n - y)) by ext; simp,eu_smul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.sqrt_sq (eu_nonneg _),eu_sq]
    exact hf
  · refine split.mono fun n h w => ?_
    obtain ⟨y,hc,hf⟩ := h w.val.place
    rw [ice]
    refine ⟨d^n • y, ?_, (cold_smul ..).trans hc⟩
    intro i
    rw [eq,scale,Pi.smul_apply,smul_eq_mul,map_mul,map_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (w.val.abv.nonneg _) _)
    rw [F, ite_eq_right (by simp)] at hf
    exact (le_ciSup (Finite.bddAbove_range _) i).trans hf

open TensorPrice

variable {E : Type} [Field E]

private lemma undo {E' : Type} [Field E'] (e : E ≃+* E') (x : Obj E Plane) :
    Obj.base e.symm.toRingHom (Obj.base e.toRingHom x) = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  change (Raw.base (e.symm.toRingHom.comp e.toRingHom) r).obj = r.obj
  rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id E by simp]
  rfl

omit [NumberField K] in
private lemma base_swivel (e : E ≃+* K) {p : Price E Plane} (hp : Cube.Base p) :
    ∃ q : Price K Plane, Cube.Base q ∧ ∀ x, q (Obj.base e.toRingHom x) = p x := by
  obtain ⟨q,h⟩ := extend_field e.toRingHom p
  refine ⟨q, ⟨(extended_d _ _ _ h).trans hp.dist, fun s d lo => ?_⟩, h⟩
  obtain ⟨r,g⟩ := extend_field e.symm.toRingHom s
  have rp := hp.minimal r ((extended_d _ _ _ g).trans d) (fun x => by
    simpa only [← g,undo,h] using lo (Obj.base e.toRingHom x))
  subst r
  ext x; rw [← g,← h, show Obj.base e.toRingHom _ = x from undo e.symm x]

variable [NumberField E] [Laws]

private lemma wiped_back (win : Upgrade) (e : E ≃+* K) {p : Price E Plane}
    (hp : Cube.Base p) (L : Layout Plane X) {x : X → E} (hx : x ≠ 0) (hδ : 0 < δ)
    (a : Place E → ℝ) (ha : HasFiniteSupport a)
    (neg : (∑ᶠ w, w.weight * a w) < 0)
    (split : ∃ᶠ n : ℕ in atTop, ∀ w, ∃ y,
      (y ≠ 0 → HeightBound.cost p (Raw.of (L.pow n) y).obj ≤ n * (HeightBound.cost p (Raw.of L x).obj - δ)) ∧
      F w (tpow x n - y) ≤ Real.exp (n * a w)) :
    False := by
  obtain ⟨q,hq,h⟩ := base_swivel e hp
  obtain ⟨v,tight,-,hv⟩ := hq.profile K.subtype
  have := Cube.Geodesic.geometry K.subtype
  have sq : Cube.Square q := Cube.reduction Cube.Challenge.wins hq
  have coarse : ThermalPrice.Height K v := TensorHeight.height_of_fence K q v hv (TensorHeight.fence_plane q
    (fun s => TensorHeight.fence_square q hq.dist sq s))
  let i := e.toRingHom
  have nz {Y : Type} (y : Y → E) (hy : y ≠ 0) : i ∘ y ≠ 0 :=
    fun g => hy (funext fun j => (map_eq_zero i).mp (congrFun g j))
  refine wiped win tight coarse L (nz _ hx) hδ _ (Place.hasFiniteSupport_comap i ha)
    ((Place.weighted_comap i ha).trans_lt neg) ?_
  have ice {Y : Type} [Finite Y] [Nonempty Y] (M : Layout Plane Y)
      {y : Y → E} (hy : y ≠ 0) :
      frost v M (i ∘ y) = HeightBound.cost p (Raw.of M y).obj := by
    have raw : (Raw.of M (i ∘ y)).obj ≠ 0 := mt Raw.obj_zero.mp (nz _ hy)
    rw [frost, cold, hv, Price.ρ_of _ raw, Real.log_rpow (by norm_num)]
    rw [HeightBound.cost, ← h]
    rfl
  refine split.mono fun n g w => ?_
  obtain ⟨y,hc,hf⟩ := g (w.comap i)
  refine ⟨i ∘ y, ?_, ?_⟩
  · by_cases hy : y = 0
    · rw [hy,show i ∘ (0 : (Fin n → X) → E) = 0 by ext; simp, cold_zero]
      exact (Real.exp_pos _).le
    rw [← exp_frost _ _ (nz _ hy),Real.exp_le_exp, ice _ hy, ice _ hx]
    exact hc hy
  · simpa only [F,Place.base_comap,Place.abv_comap,Pi.sub_apply,map_sub,tpow,tpi,
      map_prod,Function.comp_apply] using hf

private theorem wiped_obstruction (win : Upgrade) : Obstruction := by
  constructor
  intro E _ _ _ p hp X _ L x hx V all bound δ hδ a neg
  have : Nonempty X := (Function.ne_iff.mp hx).nonempty
  let b (w : Place E) := if w ∈ V then a w else 0
  have fs : support b ⊆ (V : Set (Place E)) := fun _ h => by_contradiction fun hw => h (ite_eq_right hw)
  obtain ⟨ι⟩ := (inferInstance : Nonempty (E →+* ℂ))
  let K := ι.fieldRange
  let e : E ≃+* K := ι.rangeRestrictFieldEquiv
  have := NumberField.of_ringEquiv _ _ e
  apply not_frequently.mp
  intro bad
  refine wiped_back win e (p := p) ⟨hp.d,hp.least⟩ L hx hδ b (V.finite_toSet.subset fs) ?_ ?_
  · rw [finsum_eq_sum_of_support_subset (s := V)]
    · refine lt_of_eq_of_lt (Finset.sum_congr rfl (fun w hw => ?_)) neg
      rw [show b w = a w from ite_eq_left hw]
    · intro w h
      exact fs (right_ne_zero_of_mul h)
  · refine bad.mono fun n g w => ?_
    by_cases hw : w ∈ V
    · obtain ⟨t,y,split,hy,hf⟩ := g w hw
      refine ⟨y,hy,?_⟩
      rwa [split,add_sub_cancel_right,show b w = a w from ite_eq_left hw]
    · refine ⟨0, fun h => (h rfl).elim, ?_⟩
      rw [sub_zero, F, ite_eq_right (mt (all w) hw), show b w = 0 from ite_eq_right hw, mul_zero,Real.exp_zero]
      refine ciSup_le fun i => ?_
      rw [tpow,tpi,map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => bound w hw _)

end

/-!
### Warm upper and lower bounds

At low enough temperature our counterexample will look bad
for payment, using its archimedean splittings
(`HeightSplit.chilly`). But also we have a payment for a certain
test (`pieced`). This gives the obstruction for
certain kinds of splittings (`ColdEstimate.melt`).
-/

open Topology

variable {t : ℝ} {s : Finset Plane} {S : Finset (FinPlace K)}
variable {σ : K →+* ℂ}
variable {L : Layout Plane X} {x : X → K} {m : ℝ} {a : (K →+* ℂ) → ℝ} {b : S → ℝ}

-- As arch_realises in CostBounds
lemma lift_arch : ∃ τ, realises K τ = σ := by
  let D : IntermediateField ℚ ℂ :=
    K.toIntermediateField (by intro; simp)
  have : NumberField D := inferInstanceAs (NumberField K)
  obtain ⟨τ,e⟩ := Fields.exists_extend
    (show D →ₐ[ℚ] ℂ from σ.toRatAlgHom)
    (.inl (Eq.trans_lt (trdeg_eq_zero (R := ℚ) (A := D)) Cardinal.aleph0_pos))
  exact ⟨τ,RingHom.ext e⟩

omit [Nonempty X] in
lemma eu_bill (σ : K →+* ℂ) {d : ℝ} (h : ArchimedeanNormBound x d) :
    eu (σ ∘ x) ≤ Real.exp d := by
  obtain ⟨τ,rfl⟩ := lift_arch (σ := σ)
  exact h τ

def chill (v : Profile) (s : Finset Plane) : ℝ := v.overhead s * Real.log 2
def toast (s : Finset Plane) (t : ℝ) : ℝ := max 1 (width s + t) * Real.log 2

lemma chill_nn (v : Profile) (s : Finset Plane) : 0 ≤ chill v s :=
  mul_nonneg (v.overhead_nn s) (Real.log_nonneg (by norm_num))

def fare (p : LocalFamily K v t) (σ : K →+* ℂ) (L : Layout Plane X) (x : X → K) :=
  (priceAt p (some σ)).ρ L x

omit [NumberField K] in
lemma fare_le (p : LocalFamily K v t) {d}
    (h : cold v L x ≤ Real.exp m) (e : eu (σ ∘ x) ≤ Real.exp d) :
    fare p σ L x ≤ Real.exp (m+d*t) := by
  refine ((priceAt p (some σ)).upper L x).trans ?_
  rw [Real.exp_add,Real.exp_mul]
  exact mul_le_mul h (Real.rpow_le_rpow (eu_nonneg _) e (priceAt p none).tpos.le)
    (Real.rpow_nonneg (eu_nonneg _) _) (Real.exp_pos _).le

omit [NumberField K] in
lemma fare_add (hL : L.supp ⊆ s) {p : LocalFamily K v t} {y}
    (h : fare p σ L x ≤ Real.exp m) (g : fare p σ L y ≤ Real.exp m) :
    fare p σ L (x+y) ≤ Real.exp (m + toast s t) := by
  let P := priceAt p (some σ)
  let w := max 1 (width s + t)
  have hw : 0 < w := zero_lt_one.trans_le (le_max_left ..)
  rw [fare, ← Real.rpow_le_rpow_iff (P.nn ..) (Real.exp_pos _).le (inv_pos.mpr hw)]
  refine (priceAt_triangle p (some σ) hw (le_max_right ..) hL x y).trans ?_
  refine (add_le_add (Real.rpow_le_rpow (P.nn ..) h (inv_pos.mpr hw).le)
    (Real.rpow_le_rpow (P.nn ..) g (inv_pos.mpr hw).le)).trans_eq ?_
  rw [Real.exp_add, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le]
  rw [toast, two_exp, Real.rpow_rpow_inv (by norm_num) hw.ne', mul_two]

omit [NumberField K] [Nonempty X] in
lemma fare_pow (p : LocalFamily K v t) (σ : K →+* ℂ)
    (L : Layout Plane X) (x : X → K) (n : ℕ) :
    fare p σ (L.pow n) (tpow x n) = fare p σ L x ^ n :=
  (priceAt p _).pow ..

def ColdEstimate (v : Profile) (L : Layout Plane X) (x : X → K) (m : ℝ)
    (a : (K →+* ℂ) → ℝ) : Prop :=
  cold v L x = Real.exp m ∧
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ σ (p : LocalFamily K v t), fare p σ L x ≤ Real.exp (m + a σ * t)

omit [NumberField K] in
lemma ColdEstimate.pow (ch : ColdEstimate v L x m a) (n : ℕ) :
    ColdEstimate v (L.pow n) (tpow x n) (n*m) (fun σ => n*a σ) :=
  ⟨cold_pow ch.1 _, ch.2.mono fun t h σ p => by
    rw [fare_pow, mul_assoc, ← mul_add, Real.exp_nat_mul]
    exact pow_le_pow_left₀ ((priceAt p _).nn ..) (h σ p) _⟩

lemma cools (d : ℝ) {δ : ℝ} (h : 0 < δ) (a : (K →+* ℂ) → ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ σ, d*t ≤ δ + a σ * t :=
  eventually_all.mpr fun σ =>
    (show Continuous (fun t => d*t) from by fun_prop).continuousWithinAt.eventually_lt
      (show Continuous (fun t => δ + a σ * t) from by fun_prop).continuousWithinAt (by simpa)
    |>.mono fun _ e => e.le

lemma HeightSplit.chilly (h : HeightSplit v S L x a b δ) (hL : L.supp ⊆ s) :
    ColdEstimate v L x (frost v L x) a := by
  let m := frost v L x
  have ice : cold v L x = Real.exp m := (exp_frost _ _ h.sturdy.ne).symm
  refine ⟨ice, ?_⟩
  obtain ⟨d,hd⟩ : ∃ d, ArchimedeanNormBound x d ∧ ∀ σ, a σ ≤ d := by
    obtain ⟨σ,g⟩ := Finite.exists_max a
    obtain ⟨d,g'⟩ := arch_exists x
    exact ⟨max d (a σ), g'.mono (le_max_left ..), fun _ => (g _).trans (le_max_right ..)⟩
  filter_upwards [cools (d+Real.log 2) h.pos a] with t g σ p
  let P := priceAt p (some σ)
  let r := m + a σ * t
  by_contra! lt
  have pos : 0 < P.log L x - r := by
    rw [sub_pos, ← Real.exp_lt_exp, P.exp_log _ h.sturdy.ne]
    exact lt
  obtain ⟨n,⟨y,he,hy⟩,hn,large⟩ :=
    ((h.arch σ).and_eventually ((eventually_ge_atTop 1).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually
        (eventually_gt_atTop (chill v s + toast s t))))).exists
  let z := tpow x n - y
  have plus : z + y = tpow x n := sub_add_cancel ..
  have hP := (L.supp_pow n).trans hL
  have cheap : cold v (L.pow n) z ≤ Real.exp (n*m + chill v s) := by
    rw [show z = tpow x n + -y from sub_eq_add_neg ..]
    exact cold_plus hP (cold_pow ice n).le ((cold_neg ..).trans <| hy.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ h.pos.le)
        (Nat.cast_nonneg _))))
  have small : eu (σ ∘ y) ≤ Real.exp (n * (d + Real.log 2)) := by
    rw [show σ ∘ y = -(σ ∘ z) + σ ∘ tpow x n by rw [← plus]; ext; simp]
    refine (eu_add ..).trans ?_
    rw [eu_neg]
    refine (add_le_add (he.trans <| Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left (hd.2 σ) (Nat.cast_nonneg n))
      (eu_bill σ (hd.1.pow n))).trans ?_
    rw [mul_add,Real.exp_add, ← mul_two]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nth_rw 1 [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_left (Real.log_nonneg (by norm_num))
      (by exact_mod_cast hn))
  apply large.not_ge
  rw [mul_sub, sub_le_iff_le_add', ← add_assoc, ← Real.exp_le_exp, Real.exp_nat_mul,
      P.exp_log _ h.sturdy.ne]
  change fare p σ L x ^ n ≤ _
  rw [← fare_pow, ← plus]
  refine fare_add hP ((fare_le p cheap he).trans_eq (by dsimp only [r]; congr 1; ring))
    ((fare_le p hy small).trans (Real.exp_le_exp.mpr ?_))
  dsimp only [r,m]
  linear_combination (n:ℝ) * (g σ) + (chill_nn v s)

variable [Gauge.ScalarCover.{0}]

-- Adapts Barrier.basis_bound, paying with the LocalFamily surplus (so use
-- also that the dyadic price is bounded by cold price).
lemma pieced (coarse : ThermalPrice.Height K v) (tight : v.Tight) (ht : 0 < t)
    {z : X → K} (hz : ∀ i, IsIntegral ℤ (z i))
    (bill : ∀ w, FinitePlaceNormBound w.val z (b w))
    {d : (K →+* ℂ) → ℝ} (bound : ∀ (p : LocalFamily K v t) σ, fare p σ L z ≤ Real.exp (d σ)) :
    cold v L z ≤ Real.exp ((Gauge.fieldLoss K + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b)*t + 𝔼 σ, d σ) := by
  by_cases h : z = 0
  · rw [h, cold_zero]
    exact (Real.exp_pos _).le
  obtain ⟨c,hc,hcz,r⟩ := coat ⟨h,hz⟩ bill
  obtain ⟨p,hp⟩ := surplus_survives coarse tight ht L hcz
  calc
    _ ≤ cold v L (c • z) := by simpa [hc] using cold_smul v L c⁻¹ (c • z)
    _ ≤ Real.exp (arch p L (c • z)) := by
      rw [← exp_frost _ _ hcz.ne,Real.exp_le_exp]
      unfold surplus at hp
      linarith only [hp,dy_sturdy (priceAt p none) L hcz]
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      refine le_trans (b := 𝔼 σ, ((Gauge.fieldLoss K + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b)*t + d σ))
        (Finset.expect_le_expect fun σ _ => LocalPrice.log_le hcz.ne ?_) ?_
      · obtain ⟨τ,rfl⟩ := lift_arch (σ := σ)
        rw [LocalPrice.smul,Real.exp_add,Real.exp_mul]
        exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (r τ) ht.le)
          (bound p _) ((priceAt p _).nn ..) (by positivity)
      · rw [Finset.expect_add_distrib,Fintype.expect_const]

-- Adapts Barrier.block and barrier. CoefficientWeight eventuality uniform in k
-- (ColdEstimate at *original* x).
lemma ColdEstimate.melt (ch : ColdEstimate v L x m a) (hL : L.supp ⊆ s)
    (coarse : ThermalPrice.Height K v) (tight : v.Tight) {d : ℝ}
    (many : ∀ k : ℕ, ∃ y, cold v (L.pow k) y ≤ Real.exp (k*m-k) ∧ ArchimedeanNormBound y (k*d) ∧
      (∀ i, IsIntegral ℤ ((tpow x k-y) i)) ∧ (∀ w, FinitePlaceNormBound w.val (tpow x k-y) (k*b w))) :
    0 ≤ (𝔼 σ, a σ) + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b := by
  by_contra! neg
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,c,g⟩ := (ht.and (ch.2.and (cools d zero_lt_one a))).exists
  obtain ⟨k,hk,hk'⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (chill v s))).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (neg_pos.mpr neg) ht)).eventually
      (eventually_gt_atTop (Gauge.fieldLoss K*t + toast s t + chill v s)))).exists
  obtain ⟨y,hy,hd,hz,bill⟩ := many k
  let D σ := k*(m+a σ*t) + toast s t
  let u := (Gauge.fieldLoss K + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum (fun w => k*b w))*t + 𝔼 σ, D σ
  have hP := (L.supp_pow k).trans hL
  have paid : cold v (L.pow k) (tpow x k-y) ≤ Real.exp u := by
    refine pieced coarse tight ht hz bill (fun p σ => ?_)
    dsimp only [D]
    rw [sub_eq_add_neg]
    refine fare_add hP ?_ ?_
    · rw [fare_pow, Real.exp_nat_mul]
      exact pow_le_pow_left₀ ((priceAt p _).nn ..) (c σ p) _
    · have ny : fare p σ (L.pow k) (-y) = fare p σ (L.pow k) y := by
        simpa [fare] using (priceAt p (some σ)).smul (L.pow k) (-1) y
      rw [ny]
      refine (fare_le p hy (eu_bill σ hd)).trans (Real.exp_le_exp.mpr ?_)
      linear_combination (k:ℝ) * (g σ)
  have lower : k*m ≤ max u (k*m-k) + chill v s := by
    rw [← Real.exp_le_exp, ← cold_pow ch.1, ← sub_add_cancel (tpow x k) y]
    exact cold_plus hP (paid.trans (Real.exp_le_exp.mpr (le_max_left ..)))
      (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
  rcases le_total u (k*m-k) with h | h
  · rw [max_eq_right h] at lower
    linarith only [hk,lower]
  · rw [max_eq_left h] at lower
    dsimp only [u,D] at lower
    rw [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum_mul,Finset.expect_add_distrib,Fintype.expect_const,
      ← Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const,
      ← Finset.expect_mul] at lower
    linarith only [lower,hk']

/-!
### The amplification step

Close adaptation of `PadicSchanuel.LocalWeights.FinitePlaceBound`. Same packing
construction in `amplify` and `obstacle` there (inside proof terms).
We reuse what we can, including gluing; also adapt substantial code,
e.g., building both cooled and warm terms that we'll need for
our stronger obstruction (the old `amplify` as a theorem returns
an inequality rather than the terms).
-/

lemma stack {I : Type} [Fintype I] [Nonempty I]
    (coarse : ThermalPrice.Height K v) (tight : v.Tight)
    (hL : L.supp ⊆ s) (ha : ColdEstimate v L x m a)
    {c : ℝ} (hc : 0 ≤ c)
    {slope : S → ℝ} (hn : ∀ w, 0 ≤ slope w)
    (r : I → ℝ)
    (y : I → X → K) (hy : ∑ i, y i = x) (hi : ∀ i j, IsIntegral ℤ (y i j))
    (cheap : ∀ i, cold v L (y i) ≤
      Real.exp ((m - 1 - v.overhead s * Real.log (Fintype.card I)) + c*r i))
    {b : S → ℝ} (bill : ∀ i w, FinitePlaceNormBound w.val (y i) (b w - slope w * r i)) :
    0 ≤ (𝔼 σ, a σ) + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b := by
  let j := Real.log (Fintype.card I)
  let n := m - 1 - v.overhead s * j
  obtain ⟨d,hd⟩ : ∃ d, ∀ i, ArchimedeanNormBound (y i) d := by
    choose D h using fun i => arch_exists (y i)
    obtain ⟨i,maxi⟩ := Finite.exists_max D
    exact ⟨D i, fun j => (h j).mono (maxi j)⟩
  refine ha.melt hL coarse tight (d := j+d) fun k => ?_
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
  refine ⟨∑ f, cool f, ?_, ?_, ?_, ?_⟩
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

lemma recoil (coarse : ThermalPrice.Height K v) (tight : v.Tight)
    (hL : L.supp ⊆ s) (ha : ColdEstimate v L x m a) (hx : NonzeroIntegral x)
    (hδ : 0 < δ)
    (split : ∃ᶠ n : ℕ in atTop, ∀ w, ∃ y,
      FinitePlaceNormBound w.val (tpow x n - y) (n * b w) ∧
      cold v (L.pow n) y ≤ Real.exp (n * (m - δ))) :
    0 ≤ (𝔼 σ, a σ) + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b := by
  have st n : NonzeroIntegral (tpow x n) := sturdy_prod (fun _ => hx)
  wlog neg : ∀ w, b w ≤ 0 generalizing b
  · refine le_trans (this (b := fun w => min (b w) 0) ?_ (fun _ => min_le_right ..))
      (add_le_add le_rfl (weightedSum_mono (fun _ => min_le_left ..)))
    refine split.mono fun n hloc w => ?_
    rcases le_total (b w) 0 with h | h
    · rw [min_eq_left h]; exact hloc w
    rw [min_eq_right h]
    refine ⟨0, ?_, ?_⟩
    · rw [sub_zero,mul_zero]; exact .int (st n).int
    · rw [cold_zero]; positivity
  let A := 𝔼 σ, a σ
  change 0 ≤ A + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b
  let W := v.overhead s * Real.log 2
  let E := v.overhead s * Real.log S.card
  suffices H : ∀ α : ℝ, 0 < α → 0 ≤ A + (1-α)*OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b by
    have cont : Continuous (fun α : ℝ => A + (1-α)*OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum b) := by fun_prop
    simpa using ge_of_tendsto
      (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall H)
  intro α hα
  obtain ⟨c,hc⟩ := exists_gt (max 0 ((W + 1 + W) / α))
  rw [max_lt_iff, div_lt_iff₀ hα] at hc
  obtain ⟨n,localSplits,hn,large⟩ := (split.and_eventually ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually
      (eventually_gt_atTop (E + max 0 (1 + W - c*(α-1))))))).exists
  rw [add_comm, ← lt_sub_iff_add_lt, max_lt_iff] at large
  have hP := (L.supp_pow n).trans hL
  obtain ⟨y,yi,hbill,cheap⟩ := glue hP (st n).int
    (fun w => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg w))
    localSplits
  have hp := (ha.pow n).1
  change _ ≤ Real.exp (n*(m-δ) + E) at cheap
  have sz : cold v (L.pow n) (tpow x n - y) ≤ Real.exp (n*m + W) := by
    rw [sub_eq_add_neg]
    refine cold_plus hP hp.le ((cold_neg ..).trans (cheap.trans (Real.exp_le_exp.mpr ?_)))
    linarith only [large.1]
  suffices h : 0 ≤ (𝔼 σ, n*a σ) + OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum (fun w => (n*(1-α))*b w) by
    rw [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.weightedSum_mul, mul_assoc, ← Finset.mul_expect, ← mul_add] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine stack coarse tight hP (ha.pow n) hc.1.le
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
    · exact cheap.trans (Real.exp_le_exp.mpr (by dsimp only [cond]; linarith only [large.2]))
    · exact sz.trans (Real.exp_le_exp.mpr (by dsimp only [cond]; linarith only [hc.2]))
  · rintro (_|_) w
    · exact (FinitePlaceNormBound.int yi).mono (le_of_eq (by dsimp only [cond]; ring))
    · exact (hbill w).mono (le_of_eq (by dsimp only [cond]; ring))

theorem dominates : Upgrade := by
  intro K _ X _ _ v S L x a b δ h
  have hL := (L.finite_supp.coe_toFinset).symm.subset
  exact h.neg.not_ge (recoil h.coarse h.tight hL (h.chilly hL) h.sturdy h.pos h.fins)

end

public theorem of_prerequisites [Gauge.ScalarCover.{0}] [TensorPrice.Laws] : Obstruction :=
  wiped_obstruction dominates

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Rivet
