module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Zeros and determinants

Application of the spectral theorem to arbitrary pair and isobar data. The
weak correspondence and purity inputs suffice throughout (we do not need
the inverse theorem).
-/

noncomputable section

open Filter Complex NumberField
open scoped Topology

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ZProof

open Analysis.Langlands HeckeLFunctions

section Clearing

open MerUnits

theorem ord_linear (a z : ℂ) : (linearFactor a).ord z = if z = a then 1 else 0 := by
  have e : linearFactor a = X.translate (-a) := by ext; simp [linearFactor, sub_eq_add_neg]
  simp only [e, ord_translate, ord_X, ← sub_eq_add_neg, sub_eq_zero]

theorem growth_linear (a : ℂ) : (linearFactor a).EntireOrderOne where
  ord_nonneg z := by rw [ord_linear]; split <;> norm_num
  growth r hr := by
    refine ⟨1 + ‖a‖, by positivity, fun z => ?_⟩
    calc
      ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le ..
      _ ≤ (1 + ‖a‖) * (1 + ‖z‖) := by nlinarith [norm_nonneg a, norm_nonneg z]
      _ ≤ (1 + ‖a‖) * (1 + ‖z‖) ^ r :=
        mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by simp) hr.le) (by positivity)
      _ ≤ _ := Real.add_one_le_exp _ |>.trans' (by linarith)

def entireOne : Submonoid MerUnits where
  carrier := {f | f.EntireOrderOne}
  one_mem' := by
    refine ⟨by simp, fun r _ => ⟨1, zero_lt_one, fun z => ?_⟩⟩
    rw [one_apply, norm_one]
    exact Real.one_le_exp (by positivity)
  mul_mem' := by
    intro f g (hf : f.EntireOrderOne) (hg : g.EntireOrderOne)
    refine ⟨fun z => ?_, fun r hr => ?_⟩
    · rw [ord_mul]
      exact add_nonneg (hf.ord_nonneg _) (hg.ord_nonneg _)
    · obtain ⟨C,hC,H⟩ := hf.growth r hr
      obtain ⟨D,hD,J⟩ := hg.growth r hr
      refine ⟨C+D, add_pos hC hD, fun z => ?_⟩
      rw [mul_apply (hf.ord_nonneg _) (hg.ord_nonneg _), norm_mul, add_mul, Real.exp_add]
      exact mul_le_mul (H z) (J z) (norm_nonneg _) (Real.exp_pos _).le

variable {b : ℝ → ℕ} (h : (Function.support b).Finite)


def factor (t : ℝ) := linearFactor (-I * t) * linearFactor (1 - I * t)

theorem clearing_eq {s : Finset ℝ} (hs : Function.support b ⊆ s) :
    clearing b = ∏ t ∈ s, factor t ^ b t := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro t ht
  apply hs
  intro (e : b t = 0)
  exact ht (by simp [e])

theorem factor_mem (t : ℝ) : factor t ∈ entireOne :=
  entireOne.mul_mem (growth_linear _) (growth_linear _)

include h

theorem clearing_entire : (clearing b).EntireOrderOne := by
  rw [clearing_eq (s := h.toFinset) (by simp)]
  exact entireOne.prod_mem fun t _ => entireOne.pow_mem (factor_mem t) _

theorem clears (m : ℝ → ℕ) (z : ℂ) :
    0 ≤ (clearing b).ord z + EulerData.signedSpectrum m b z := by
  have hn := (clearing_entire h).ord_nonneg z
  unfold EulerData.signedSpectrum
  split
  · omega
  split
  · rename_i hz
    let t := -z.im
    let s := insert t h.toFinset
    have hf : 1 ≤ (factor t).ord z := by
      rw [factor, ord_mul, ord_linear, ord_linear]
      rcases hz with h0|h1
      · rw [ite_eq_left (show z = -I * t by apply Complex.ext <;> simp [t,h0])]
        split <;> norm_num
      · rw [ite_eq_left (show z = 1 - I * t by apply Complex.ext <;> simp [t,h1])]
        split <;> norm_num
    have hs : Function.support b ⊆ s := by
      intro x hx
      exact Finset.mem_insert_of_mem (h.mem_toFinset.mpr hx)
    rw [clearing_eq hs, ord_prod, ← sub_eq_add_neg, sub_nonneg]
    calc
      (b t : ℤ) ≤ (b t : ℤ) * (factor t).ord z := le_mul_of_one_le_right (by positivity) hf
      _ = (factor t ^ b t).ord z := (ord_pow ..).symm
      _ ≤ _ := Finset.single_le_sum (f := fun x => (factor x ^ b x).ord z) (fun x _ => by
          have he : (factor x ^ b x).EntireOrderOne := entireOne.pow_mem (factor_mem x) _
          exact he.ord_nonneg _) (Finset.mem_insert_self ..)
  · omega

end Clearing

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

section Analytic

open EulerData

theorem finite_order (D : EulerData F) (z : ℂ) :
    D.L.ord z = D.completedCentered.ord z + trivialZeros D z := by
  have h : D.archFactor.ord z = -(trivialZeros D z : ℤ) := by
    rw [archFactor, MerUnits.ord_ofShifts, trivialZeros]
    classical
    congr 2
    apply Multiset.countP_congr rfl
    intro μ _
    apply propext
    apply exists_congr
    intro j
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  rw [ord_completedCentered, ord_completed, h]
  abel

theorem law [HasSpectra K] [EulerBounds K] (ha : SpectralAnalyticTheorem)
    (hd : DeterminantEtaTheorem)
    {E : URep.Class (ZF K ι)} {D : EulerData F} {ε : ℂˣ}
    (h : D = E.euler) (hf : D.HasFE ε) : ZeLaw D ε E := by
  subst D
  obtain ⟨m, hm⟩ := HasSpectra.spectrum E
  have ht := EulerBounds.tempered E
  have hm' := ha ht hm
  refine {
    euler := rfl
    exists_spectrum := ⟨m,hm⟩
    continuation := hm'.continuation
    fe := hf
    tempered := ht
    shifts_card := EulerBounds.shifts_card E
    rh := ?_
    divisor := fun _ hk => (ha ht hk).ord_centered
    cleared := hm'.cleared_centered _ (clearing_entire hm.b_finite) (clears hm.b_finite m)
    finite := finite_order _
    regularization := fun _ hk => hd ht hk
  }
  intro s hs
  rw [hm'.ord_centered, signedSpectrum] at hs
  by_contra he
  rw [ite_eq_right he] at hs
  split at hs <;> omega

end Analytic

section Product

variable (K ι)

public structure Additivity : Prop where
  zero : (0 : URep.Class (ZF K ι)).euler = 1
  add (x y : URep.Class (ZF K ι)) : (x + y).euler = x.euler * y.euler

variable {K ι}

structure Good (x : URep.Class (ZF K ι)) (D : EulerData F) (ε : ℂˣ) (g : MerUnits) : Prop where
  euler : D = x.euler
  continuation : D.HasContinuation
  fe : D.HasFE ε
  product : D.completedCentered = g

theorem Good.zero (h : Additivity K ι) : Good (K := K) (ι := ι) 0 1 1 1 where
  euler := h.zero.symm
  continuation := EulerData.hasContinuation_one
  fe := EulerData.hasFE_one
  product := by simp [EulerData.completedCentered]

theorem Good.add {x y : URep.Class (ZF K ι)} {D D' : EulerData F} {ε ε' : ℂˣ} {g g' : MerUnits}
    (h : Additivity K ι) (hx : Good x D ε g) (hy : Good y D' ε' g') :
    Good (x+y) (D * D') (ε * ε') (g * g') where
  euler := by rw [h.add, hx.euler, hy.euler]
  continuation := hx.continuation.mul hy.continuation
  fe := hx.fe.mul hy.fe hx.continuation hy.continuation
  product := by rw [hx.continuation.completedCentered_mul hy.continuation, hx.product, hy.product]

end Product

section Fold

variable [RS.StrongFE F] [HasCoeff K] [Pu K]
  {n r : ℕ} [NeZero n] [NeZero r]
  (π : UCusp F n) (τ : UCusp F r)

variable (K ι)

include K ι in
theorem completion : RS.CompletionLaw π τ :=
  have hr := (Pu.ok (K := K) ι).ramanujan
  RS.StrongFE.law _ _ (hr _ le_top π) (hr _ le_top τ)

theorem cusp : Good (coeff K ι π * coeff K ι τ) (π.pair τ) (π.pairRootNumber τ)
    (π.pair τ).completedCentered where
  euler := ((Pu.ok ι).pair le_top le_top _ _).symm
  continuation := (completion K ι π τ).continuation
  fe := (completion K ι π τ).fe
  product := rfl

variable {K ι}

theorem row (h : Additivity K ι) (J : Isobar F) :
    Good (coeff K ι π * J.coeff K ι)
      (J.map (fun q => π.pair q.cusp)).prod
      (J.map (fun q => π.pairRootNumber q.cusp)).prod
      (J.map (fun q => (π.pair q.cusp).completedCentered)).prod := by
  induction J using Multiset.induction_on with
  | empty => simpa using Good.zero h
  | cons q J ih =>
    simp only [Isobar.coeff_cons, mul_add, Multiset.map_cons, Multiset.prod_cons]
    exact Good.add h (cusp K ι _ q.cusp) ih

theorem isobar (h : Additivity K ι) (M J : Isobar F) :
    Good (M.coeff K ι * J.coeff K ι) (M.pair J) (M.pairRootNumber J)
      (M.map (fun p => (J.map (fun q => (p.cusp.pair q.cusp).completedCentered)).prod)).prod := by
  unfold Isobar.pair Isobar.pairRootNumber
  induction M using Multiset.induction_on with
  | empty => simpa using Good.zero h
  | cons p M ih =>
    simp only [Isobar.coeff_cons, add_mul, Multiset.map_cons, Multiset.prod_cons]
    exact Good.add h (row p.cusp h J) ih

end Fold

section Time

variable {G : Type} [Group G] [TopologicalSpace G]
  (X : URep.Class (TimeGroup G))

def line (c : ℝ) : URep.Class (TimeGroup G) :=
  .line ((timeChar c).comp (.fst _ _)) (fun _ => norm_timeChar ..)

open URep.Class

theorem time (c : ℝ) : X.timeMult c = (line c).homDim X := by
  erw [timeMult, homDim, line, toClass_line, ← FRep.Class.homDim_cl, rep_cl]
  rfl

end Time

variable (K ι) [HasCoeff K] [HasPicard K] [Picard K]
  {n r : ℕ} [NeZero n] [NeZero r]
  (π : UCusp F n) (τ : UCusp F r)

omit [FullLocal K] [Stabilizers K] in
theorem shift [TwistCorr K] (c : ℝ) :
    coeff K ι (π.shift c) = coeff K ι π * line c := by
  erw [UCusp.shift, TwistCorr.twist]
  congr 1
  erw [URep.Class.lineUnit, line]
  congr 1
  ext z
  have e : Real.log (IdeleClass.modulus F (picardGeom K ι z)) = z.1.toAdd := by
    have := congrArg Multiplicative.toAdd (show IdeleClass.time F (picardGeom K ι z) = z.1⁻¹ by
      rw [picardGeom_apply, map_inv, Picard.time])
    exact neg_injective this
  change (HeckeChar.normPow F (I * c) (picardGeom K ι z) : ℂ) = timeChar c z.1
  rw [HeckeChar.coe_normPow, e, timeChar_apply]

variable [WeakCorr K] [TwistCorr K] [Pu K]

open Classical in
theorem pair_mult (c : ℝ) :
    (coeff K ι π * coeff K ι τ).timeMult c =
      if RS.Exceptional π τ c then 1 else 0 := by
  rw [time, mul_comm, URep.Class.homDim_mul_right, ← WeakCorr.dual, mul_comm,
    ← shift, URep.Class.homDim_eq_of_simple _ _ (WeakCorr.simple ..) (WeakCorr.simple ..)]
  apply if_congr _ rfl rfl
  constructor
  · intro e
    have d : r = n := by simpa only [WeakCorr.dim] using congrArg URep.Class.dim e
    subst r
    exact ⟨rfl, (Pu.ok ι).inj le_top e.symm⟩
  · rintro ⟨rfl,h⟩
    subst π
    rfl

variable [HasSpectra K] [EulerBounds K]

open EulerData

section Poles

omit [TwistCorr K] [WeakCorr K] [HasPicard K] [Picard K] in
theorem ord (ha : SpectralAnalyticTheorem) :
    ∃ m, (π.pair τ).completedCentered.ord =
      signedSpectrum m (coeff K ι π * coeff K ι τ).timeMult := by
  obtain ⟨m,hm⟩ := HasSpectra.spectrum (coeff K ι π * coeff K ι τ)
  rw [← (Pu.ok (K := K) ι).pair le_top le_top]
  exact ⟨m, (ha (EulerBounds.tempered _) hm).ord_centered⟩

include K ι

theorem simple (ha : SpectralAnalyticTheorem) (s : ℂ) :
    -1 ≤ (π.pair τ).completedCentered.ord s := by
  obtain ⟨m,e⟩ := ord K ι π τ ha
  rw [e, signedSpectrum, pair_mult]
  split_ifs <;> omega

end Poles

variable [RS.StrongFE F]

public theorem zeros (h : Additivity K ι) (ha : SpectralAnalyticTheorem)
    (hd : DeterminantEtaTheorem) : Ze K ι where
  cusp p q :=
    have g := cusp K ι p q
    ⟨law ha hd g.euler g.fe, simple K ι p q ha⟩
  isobar M J :=
    have g := isobar h M J
    law ha hd g.euler g.fe
  product M J := (isobar h M J).product
