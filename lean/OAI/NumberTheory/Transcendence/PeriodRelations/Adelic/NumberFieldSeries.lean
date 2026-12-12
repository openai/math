module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.ApproximationCriterion
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Strict series over a number field
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
open Arith PowerSeries Filter
open scoped Topology

/-! ## Growth at a place -/

section Growth
variable {K : Type} [Field K] (u : AbsoluteValue K ℝ) (s : ℝ)

/-- Coefficients admit a geometric bound with radius strictly larger than s. -/
def OverConv (a : PowerSeries K) : Prop :=
  ∃ C r : ℝ, s < r ∧ ∀ k, u (coeff k a) * r ^ k ≤ C

lemma overConv_zero_iff (a : PowerSeries K) :
    OverConv u 0 a ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ k, u (coeff k a) ≤ C ^ (k+1) := by
  constructor
  · rintro ⟨B,r,hr,h⟩
    refine ⟨max 1 (max B r⁻¹), le_max_left .., fun k => ?_⟩
    have hk := (le_div_iff₀ (by positivity : 0 < r^k)).mpr (h k)
    rw [div_eq_mul_inv, ← inv_pow] at hk
    rw [pow_succ']
    exact hk.trans (mul_le_mul (le_max_of_le_right (le_max_left ..))
      (pow_le_pow_left₀ (by positivity) (le_max_of_le_right (le_max_right ..)) _)
      (by positivity) (by positivity))
  · rintro ⟨B,hB,h⟩
    have hpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
    refine ⟨B,B⁻¹,by positivity,fun k => ?_⟩
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ']
    exact h k

variable {u s} {a b : PowerSeries K}

lemma overConv_iff (hs : 0 ≤ s) :
    OverConv u s a ↔ ∀ᶠ r in 𝓝[>] s, Summable (fun k => u (coeff k a) * r ^ k) := by
  constructor
  · rintro ⟨C,r,hr,h⟩
    have hr' : 0 < r := lt_of_le_of_lt hs hr
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have ht' : 0 < t := lt_of_le_of_lt hs ht.1
    refine .of_nonneg_of_le (fun _ => mul_nonneg (u.nonneg _) (by positivity)) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr').mpr ht.2)).mul_left C)
    calc
      _ = u (coeff k a) * r ^ k * (t/r) ^ k := by rw [mul_assoc, ← mul_pow,
        mul_div_cancel₀ _ hr'.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (h k) (by positivity)
  · intro h
    obtain ⟨r,hr,hsum⟩ := ((eventually_mem_nhdsWithin (a := s) (s := Set.Ioi s)).and h).exists
    have hr' : 0 < r := lt_of_le_of_lt hs hr
    exact ⟨_,r,hr,fun k => hsum.le_tsum k (fun _ _ => mul_nonneg (u.nonneg _) (by positivity))⟩

lemma OverConv.add (ha : OverConv u s a) (hb : OverConv u s b) (hs : 0 ≤ s) :
    OverConv u s (a + b) := by
  rw [overConv_iff hs] at *
  filter_upwards [ha,hb,self_mem_nhdsWithin] with r har hbr hr
  have hr' : 0 ≤ r := (lt_of_le_of_lt hs hr).le
  refine .of_nonneg_of_le (fun _ => mul_nonneg (u.nonneg _) (by positivity)) (fun k => ?_)
    (har.add hbr)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (u.add_le ..) (by positivity)

lemma OverConv.mul (ha : OverConv u s a) (hb : OverConv u s b) (hs : 0 ≤ s) :
    OverConv u s (a * b) := by
  rw [overConv_iff hs] at *
  filter_upwards [ha,hb,self_mem_nhdsWithin] with r har hbr hr
  have hr' : 0 ≤ r := (lt_of_le_of_lt hs hr).le
  refine .of_nonneg_of_le (fun _ => mul_nonneg (u.nonneg _) (by positivity)) (fun k => ?_)
    (summable_norm_sum_mul_antidiagonal_of_summable_norm har.norm hbr.norm)
  refine le_trans ?_ (Real.le_norm_self _)
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_right (u.sum_le ..) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl (fun i hi => ?_)).le
  rw [map_mul, ← Finset.mem_antidiagonal.mp hi, pow_add]
  exact mul_mul_mul_comm ..

lemma OverConv.finite (hs : 0 ≤ s) (h : ∀ᶠ k in atTop, coeff k a = 0) :
    OverConv u s a := by
  rw [overConv_iff hs]
  obtain ⟨d,hd⟩ := eventually_atTop.mp h
  refine Eventually.of_forall fun _ => summable_of_ne_finset_zero (s := Finset.range d) ?_
  intro k hk
  rw [hd k (Nat.le_of_not_gt fun l => hk (Finset.mem_range.mpr l)), map_zero, zero_mul]

end Growth

section Eval
variable {K : Type} [Field K] {F : Type*} [NormedField F] (σ : K →+* F) (z : F)

abbrev pullNorm : AbsoluteValue K ℝ :=
  (NormedField.toAbsoluteValue F).comp σ.injective

def EvalAbs (a : PowerSeries K) : Prop :=
  Summable fun k => ‖σ (coeff k a) * z ^ k‖

lemma evalAbs_le {a : PowerSeries K} {r : ℝ}
    (hr : ‖z‖ ≤ r) (h : Summable (fun k => pullNorm σ (coeff k a) * r ^ k)) :
    EvalAbs σ z a :=
  .of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) (norm_nonneg _))
    h

variable {σ z} {a b : PowerSeries K}

lemma OverConv.abs {s : ℝ} (h : OverConv (pullNorm σ) s a) (hz : ‖z‖ ≤ s) :
    EvalAbs σ z a := by
  rw [overConv_iff ((norm_nonneg z).trans hz)] at h
  obtain ⟨r,hr,h'⟩ := ((eventually_mem_nhdsWithin (a := s) (s := Set.Ioi s)).and h).exists
  exact evalAbs_le σ z (hz.trans (le_of_lt hr)) h'

lemma OverConv.eventually_abs (h : OverConv (pullNorm σ) 0 a) :
    ∀ᶠ z in 𝓝 (0 : F), EvalAbs σ z a := by
  rw [overConv_iff le_rfl] at h
  obtain ⟨r,hr,h'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and h).exists
  filter_upwards [Metric.ball_mem_nhds (0 : F) (show 0 < r from hr)] with z hz
  exact evalAbs_le σ z (mem_ball_zero_iff.mp hz).le h'

variable (σ z) in
@[simp] lemma svalK_monomial (k : ℕ) (x : K) :
    svalK σ z (monomial k x) = σ x * z ^ k := by
  simp [svalK, coeff_monomial, apply_ite]

variable (σ z)
@[simp] lemma svalK_C (x : K) : svalK σ z (C x) = σ x := by
  simpa using svalK_monomial σ z 0 x

@[simp] lemma svalK_zero : svalK σ z 0 = 0 := by simpa using svalK_C σ z 0

@[simp] lemma svalK_one : svalK σ z 1 = 1 := by simpa using svalK_C σ z 1

@[simp] lemma svalK_X : svalK σ z X = z := by
  simp [svalK, coeff_X, apply_ite]

variable {σ z}
namespace EvalAbs

variable [CompleteSpace F]

lemma hasSum (ha : EvalAbs σ z a) :
    HasSum (fun k => σ (coeff k a) * z ^ k) (svalK σ z a) :=
  (Summable.of_norm ha).hasSum

lemma svalK_add (ha : EvalAbs σ z a) (hb : EvalAbs σ z b) :
    svalK σ z (a + b) = svalK σ z a + svalK σ z b := by
  simpa only [svalK, map_add, add_mul] using (ha.hasSum.add hb.hasSum).tsum_eq

lemma svalK_mul (ha : EvalAbs σ z a) (hb : EvalAbs σ z b) :
    svalK σ z (a * b) = svalK σ z a * svalK σ z b := by
  unfold svalK
  unfold EvalAbs at *
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  refine tsum_congr (fun k => ?_)
  rw [coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [map_mul, ← Finset.mem_antidiagonal.mp hi, pow_add]
  exact mul_mul_mul_comm ..

end EvalAbs

lemma OverConv.analytic_taylor {σ : K →+* ℂ}
    (h : OverConv (pullNorm σ) 0 a) :
    AnalyticAt ℂ (fun z => svalK σ z a) 0 ∧
      taylorSeries 0 (fun z => svalK σ z a) = map σ a := by
  rw [← eventually_hasSum_iff]
  simp only [coeff_map, sub_zero]
  filter_upwards [h.eventually_abs] with z hz
  exact hz.hasSum

lemma OverConv.eventually_ne {σ : K →+* ℂ}
    (h : OverConv (pullNorm σ) 0 a) (ha : a ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), svalK σ z a ≠ 0 := by
  apply h.analytic_taylor.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro he
  apply ha
  apply map_injective σ σ.injective
  rw [map_zero, ← h.analytic_taylor.2]
  exact (taylorSeries_eq_zero_iff h.analytic_taylor.1).mpr he

end Eval

section Denom

variable {K : Type} [Field K]

def DenomGrowth (a : PowerSeries K) : Prop :=
  ∃ C : ℕ, ∀ k, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ (k+1) ∧
    ∀ j ≤ k, IsIntegral ℤ ((D : K) * coeff j a)

lemma DenomGrowth.add {a b : PowerSeries K}
    (ha : DenomGrowth a) (hb : DenomGrowth b) : DenomGrowth (a+b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  refine ⟨A*B, fun k => ?_⟩
  obtain ⟨x,xpos,hx,ha⟩ := ha k
  obtain ⟨y,ypos,hy,hb⟩ := hb k
  refine ⟨x*y,by positivity,by rw [mul_pow]; exact Nat.mul_le_mul hx hy, fun j hj => ?_⟩
  rw [Nat.cast_mul, map_add, mul_add, mul_assoc _ _ ((coeff j) b),
    mul_comm (x : K) (y : K), mul_assoc]
  exact ((isIntegral_natCast _).mul (ha _ hj)).add ((isIntegral_natCast _).mul (hb _ hj))

lemma DenomGrowth.mul {a b : PowerSeries K}
    (ha : DenomGrowth a) (hb : DenomGrowth b) : DenomGrowth (a*b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  refine ⟨A*B, fun k => ?_⟩
  obtain ⟨x,xpos,hx,ha⟩ := ha k
  obtain ⟨y,ypos,hy,hb⟩ := hb k
  refine ⟨x*y,by positivity,by rw [mul_pow]; exact Nat.mul_le_mul hx hy, fun j hj => ?_⟩
  rw [Nat.cast_mul, coeff_mul, Finset.mul_sum]
  refine IsIntegral.sum _ (fun i hi => ?_)
  rw [mul_mul_mul_comm]
  have := Finset.mem_antidiagonal.mp hi
  exact (ha _ (by omega)).mul (hb _ (by omega))

lemma DenomGrowth.finite [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {a : PowerSeries K} (h : ∀ᶠ k in atTop, coeff k a = 0) :
    DenomGrowth a := by
  have hf : (Set.range (fun k => coeff k a)).Finite := by
    obtain ⟨d,hd⟩ := eventually_atTop.mp h
    apply ((Set.finite_Iio d).image (fun k => coeff k a) |>.insert 0).subset
    rintro _ ⟨k,rfl⟩
    rcases lt_or_ge k d with lt|ge
    · exact .inr ⟨k,lt,rfl⟩
    · exact .inl (hd k ge)
  obtain ⟨d,hpos,_,hd⟩ := exists_nat_denom hf
  exact ⟨d,fun k => ⟨d,hpos,Nat.le_self_pow (by omega) _,fun j _ => hd j⟩⟩

lemma denomGrowth_map_iff {L : Type} [Field L]
    (σ : K →+* L) (a : PowerSeries K) : DenomGrowth (map σ a) ↔ DenomGrowth a := by
  let f := σ.toIntAlgHom
  simp_rw [DenomGrowth, coeff_map, ← map_natCast σ, ← map_mul]
  change (∃ C : ℕ, ∀ k, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ (k+1) ∧
    ∀ j ≤ k, IsIntegral ℤ (f ((D : K) * coeff j a))) ↔ _
  simp_rw [isIntegral_algHom_iff f f.injective]

end Denom

/-! ## The strict-series ring -/

variable {K : Type} [Field K] [NumberField K] {v : Place K} {a b : PowerSeries K}

lemma kStrict_iff :
    KStrict v a ↔ (∀ σ : K →+* ℂ, OverConv (pullNorm σ) 0 a) ∧ DenomGrowth a ∧ OverConv v.abv 1 a := by
  simp_rw [overConv_zero_iff]
  exact ⟨fun h => ⟨h.arch,h.denom,h.decay⟩, fun ⟨ha,hb,hc⟩ => ⟨ha,hb,hc⟩⟩

namespace KStrict

lemma add (ha : KStrict v a) (hb : KStrict v b) : KStrict v (a + b) := by
  rw [kStrict_iff] at *
  exact ⟨fun σ => (ha.1 σ).add (hb.1 σ) le_rfl, ha.2.1.add hb.2.1, ha.2.2.add hb.2.2 zero_le_one⟩

lemma mul (ha : KStrict v a) (hb : KStrict v b) : KStrict v (a * b) := by
  rw [kStrict_iff] at *
  exact ⟨fun σ => (ha.1 σ).mul (hb.1 σ) le_rfl, ha.2.1.mul hb.2.1, ha.2.2.mul hb.2.2 zero_le_one⟩

lemma finite (h : ∀ᶠ k in atTop, coeff k a = 0) : KStrict v a := by
  rw [kStrict_iff]
  exact ⟨fun _ => .finite le_rfl h, .finite h, .finite zero_le_one h⟩

variable (v)

lemma const (x : K) : KStrict v (C x) := by
  apply finite
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp [coeff_C, hk.ne']

lemma zero : KStrict v 0 := by simpa using const v 0

lemma one : KStrict v 1 := by simpa using const v 1

lemma x : KStrict v X := by
  apply finite
  filter_upwards [eventually_gt_atTop 1] with k hk
  simp [coeff_X, hk.ne']

end KStrict

/-- Ring of strict series. -/
def kStrictAlgebra (v : Place K) : Subalgebra K (PowerSeries K) where
  carrier := { a | KStrict v a }
  add_mem' := KStrict.add
  mul_mem' := KStrict.mul
  algebraMap_mem' := KStrict.const v

lemma mem_kStrictAlgebra : a ∈ kStrictAlgebra v ↔ KStrict v a := .rfl

namespace KStrict

lemma neg (ha : KStrict v a) : KStrict v (-a) := (kStrictAlgebra v).neg_mem ha

lemma sub (ha : KStrict v a) (hb : KStrict v b) : KStrict v (a-b) :=
  (kStrictAlgebra v).sub_mem ha hb

lemma pow (ha : KStrict v a) (k : ℕ) : KStrict v (a^k) :=
  (kStrictAlgebra v).pow_mem ha k

/-! ## Evaluation -/

lemma archAbs (ha : KStrict v a) (σ : K →+* ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), EvalAbs σ z a := ((kStrict_iff.mp ha).1 σ).eventually_abs

lemma archHasSum (ha : KStrict v a) (σ : K →+* ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => σ (coeff k a) * z ^ k) (svalK σ z a) := by
  filter_upwards [ha.archAbs σ] with z hz using hz.hasSum

lemma analyticAt (ha : KStrict v a) (σ : K →+* ℂ) :
    AnalyticAt ℂ (fun z => svalK σ z a) 0 :=
  ((kStrict_iff.mp ha).1 σ).analytic_taylor.1

lemma taylor (ha : KStrict v a) (σ : K →+* ℂ) :
    taylorSeries 0 (fun z => svalK σ z a) = map σ a :=
  ((kStrict_iff.mp ha).1 σ).analytic_taylor.2

lemma eventually_ne (ha : KStrict v a) (ha' : a ≠ 0) (σ : K →+* ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), svalK σ z a ≠ 0 :=
  ((kStrict_iff.mp ha).1 σ).eventually_ne ha'

lemma compAbs (ha : KStrict v a) :
    EvalAbs (algebraMap K v.Completion) 1 a := by
  have he : pullNorm (algebraMap K v.Completion) = v.abv := by
    ext x; exact v.norm_algebraMap x
  refine OverConv.abs (s := 1) ?_ (by simp)
  rw [he]
  exact ha.decay

lemma compHasSum (ha : KStrict v a) :
    HasSum (fun k => algebraMap K v.Completion (coeff k a))
      (svalK (algebraMap K v.Completion) 1 a) := by simpa using ha.compAbs.hasSum

end KStrict

def kStrictEval (v : Place K) : kStrictAlgebra v →ₐ[K] v.Completion where
  toFun a := svalK (algebraMap K _) 1 a
  map_add' a b := (KStrict.compAbs a.property).svalK_add (KStrict.compAbs b.property)
  map_mul' a b := (KStrict.compAbs a.property).svalK_mul (KStrict.compAbs b.property)
  map_one' := svalK_one ..
  map_zero' := svalK_zero ..
  commutes' x := svalK_C _ _ x

lemma kStrictEval_apply (a : kStrictAlgebra v) :
    kStrictEval v a = svalK (algebraMap K v.Completion) 1 a := rfl

def kStrictGerm (v : Place K) (σ : K →+* ℂ) :
    kStrictAlgebra v →+* Germ (𝓝 (0 : ℂ)) ℂ where
  toFun a := ↑(fun z => svalK σ z a)
  map_add' a b := by
    rw [← Germ.coe_add, Germ.coe_eq]
    filter_upwards [KStrict.archAbs a.property σ, KStrict.archAbs b.property σ]
      with z ha hb using ha.svalK_add hb
  map_mul' a b := by
    rw [← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [KStrict.archAbs a.property σ, KStrict.archAbs b.property σ]
      with z ha hb using ha.svalK_mul hb
  map_zero' := by simp; rfl
  map_one' := by simp; rfl

lemma kStrictGerm_apply (σ : K →+* ℂ) (a : kStrictAlgebra v) :
    kStrictGerm v σ a = ↑(fun z => svalK σ z a) := rfl

/-! ### Evaluation commutes with polynomial expressions -/

abbrev RingExpr (ι : Type) := {R : Type} → [CommRing R] → (ι → R) → R

def RingNatural {ι : Type} (f : RingExpr ι) : Prop :=
  ∀ ⦃A B : Type⦄ [CommRing A] [CommRing B] (φ : A →+* B) (x : ι → A),
    φ (f x) = f (φ ∘ x)

lemma strict_expr {ι : Type} (f : RingExpr ι) (hf : RingNatural f)
    (x : ι → PowerSeries K) (hx : ∀ i, KStrict v (x i)) :
    KStrict v (f x) ∧
    svalK (algebraMap K v.Completion) 1 (f x) =
      f (svalK (algebraMap K v.Completion) 1 ∘ x) ∧
    ∀ σ : K →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), svalK σ z (f x) = f (svalK σ z ∘ x) := by
  let y : ι → kStrictAlgebra v := fun i => ⟨x i, hx i⟩
  have h : (f y).val = f x := hf (kStrictAlgebra v).val.toRingHom y
  rw [← h]
  refine ⟨(f y).property, hf (kStrictEval v).toRingHom y, fun σ => ?_⟩
  let g := Germ.coeRingHom (𝓝 (0 : ℂ)) (R := ℂ)
  let u (i : ι) := fun z => svalK σ z (x i)
  have eq : (fun z => svalK σ z (f y).val) =ᶠ[𝓝 (0 : ℂ)] f u := by
    apply Germ.coe_eq.mp
    exact (hf (kStrictGerm v σ) y).trans (hf g u).symm
  filter_upwards [eq] with z hz
  exact hz.trans (hf (Pi.evalRingHom _ z) u)

/-! ## Transport -/

lemma extendsEmbedding {F : Type} [Field F] [IsAlgClosed F]
    (τ : K →+* qbar) (σ : K →+* F) :
    ∃ ρ : qbar →+* F, ρ.comp τ = σ := by
  let := τ.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic K qbar :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let f : qbar →ₐ[K] F := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext (fun x => f.commutes x)⟩

omit [NumberField K] in
lemma sval_map {F : Type*} [NormedField F] (ρ : qbar →+* F) (τ : K →+* qbar)
    (a : PowerSeries K) (z : F) :
    sval ρ (map τ a) z = svalK (ρ.comp τ) z a := by simp [sval,svalK]

variable {p : ℕ} [Fact p.Prime]

lemma strict_map_iff (j : qbar →+* PadicAlgCl p) (τ : K →+* qbar)
    (hj : ∀ x, ‖j (τ x)‖ = v.abv x) :
    Strict j (map τ a) ↔ KStrict v a := by
  constructor
  · intro h
    refine ⟨?_, (denomGrowth_map_iff τ a).mp h.denom, ?_⟩
    · intro σ
      obtain ⟨ρ,rfl⟩ := extendsEmbedding τ σ
      simpa using h.arch ρ
    · simpa [hj] using h.decay
  · intro h
    refine ⟨?_, ?_, (denomGrowth_map_iff τ a).mpr h.denom, ?_⟩
    · let f := τ.toRatAlgHom
      refine ⟨f.fieldRange, Module.Finite.range f.toLinearMap, fun k => ?_⟩
      rw [coeff_map, AlgHom.mem_fieldRange]
      exact ⟨_,rfl⟩
    · intro ρ
      simpa using h.arch (ρ.comp τ)
    · simpa [hj] using h.decay

lemma hasSum_map_padic (ha : KStrict v a)
    (φ : v.Completion →+* PadicAlgCl p) (hc : Continuous φ)
    (j : qbar →+* PadicAlgCl p) (τ : K →+* qbar)
    (hj : ∀ x, j (τ x) = φ (algebraMap K _ x)) :
    HasSum (fun k => j (coeff k (map τ a)))
      (φ (svalK (algebraMap K v.Completion) 1 a)) := by
  simp only [coeff_map, hj]
  exact ha.compHasSum.map φ hc

lemma sval_map_padic (ha : KStrict v a)
    (φ : v.Completion →+* PadicAlgCl p) (hc : Continuous φ)
    (j : qbar →+* PadicAlgCl p) (τ : K →+* qbar)
    (hj : ∀ x, j (τ x) = φ (algebraMap K _ x)) :
    sval j (map τ a) 1 =
      φ (svalK (algebraMap K v.Completion) 1 a) := by
  simpa [sval] using (hasSum_map_padic ha φ hc j τ hj).tsum_eq

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
