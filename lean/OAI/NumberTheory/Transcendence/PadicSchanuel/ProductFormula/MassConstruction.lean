module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.ConcentrationSpec
public import OAI.NumberTheory.Transcendence.Schanuel.Places.HeightBound
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Evaluation
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Valuations
import OAI.NumberTheory.Transcendence.Schanuel.Places.Extension
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.PolydiscPeaks
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open OAI.NumberTheory.Transcendence.Schanuel
open Places hiding Law Window
open Approximation Metric IntermediateField MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}

/-! ## Upgrading the test

Extend the variables of the test to a whole transcendence basis.

To test polynomial P in old and new variables with integer
coefficients, take a nonzero coefficient wrt new variables. Test
that old-variable polynomial, obtaining a pair of specializations
of old variables (p-adic near the target, archimedean bounded).
Thicken both specializations to all variables, with value of P
at least as large in absolute value as that of that coefficient.
-/

structure Window (a : ι → ℂ) (B : Set (ι → ℂ_[p])) (C θ : ℝ) where
  cost : 0 ≤ C
  frac : 0 ≤ θ
  I : Type
  b : I → ℂ
  tb : IsTranscendenceBasis ℚ b
  sub : Set.range a ⊆ Set.range b
  test (P : MvPolynomial I ℤ) (hp : P ≠ 0) :
    ∃ (σ : Arch) (τ : PadicAlgEquiv p),
      (∀ i, ‖σ (b i)‖ ≤ Real.exp C) ∧ (∀ i, ‖τ (b i)‖ ≤ 1) ∧
      (τ ∘ a) ∈ B ∧
      0 ≤ θ * (padicPlace τ).log (aeval b P) + (Place.arch σ).log (aeval b P)

lemma point_conjugacy {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    {b : ι → ℂ} (h : IsTranscendenceBasis ℚ b)
    (σ : ℂ ≃ₐ[ℚ] K) (x : ι → K) (hx : ∀ i, σ (b i) ∈ (ℚ⟮x i⟯).acl) :
    ∃ τ : ℂ ≃ₐ[ℚ] K, ∀ i, τ (b i) = x i := by
  have hσ : IsTranscendenceBasis ℚ (σ ∘ b) := by
    apply IsTranscendenceBasis.of_comp σ.symm.toAlgHom σ.symm.injective
    simpa [Function.comp_def]
  refine Fields.exists_equiv_tb h (tb_iff.mpr ⟨hσ.1.replace_singletons (fun i =>
    mem_acl.mp (hx i)), top_unique ?_⟩)
  rw [← (tb_iff.mp hσ).2, acl_le_acl, adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  exact acl_mono (adjoin.mono ℚ _ (Set.range x)
    (Set.singleton_subset_iff.mpr (Set.mem_range_self i))) (hx i)

section
variable {K : Type} [NormedField K] [Algebra ℚ K] [Algebra ℤ K]

lemma sum_eval {b : κ → ℂ} {a : ι → ℂ} (P : MvPolynomial (κ ⊕ ι) ℤ)
    (x : κ → K) (s : ι → K) (τ : ℂ ≃ₐ[ℚ] K)
    (hτ : ∀ i, τ (Sum.elim b a i) = Sum.elim x s i) :
    eval x (MvPolynomial.map (aeval s).toRingHom (sumRingEquiv ℤ κ ι P)) =
      τ (aeval (Sum.elim b a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih jh => rw [map_add, map_add, map_add, ih, jh, map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, map_mul, map_mul]
    rw [aeval_X, hτ]
    cases i <;> simp

lemma extend_test [Finite ι] [IsAlgClosed K] {a : ι → ℂ} (ha : AlgebraicIndependent ℚ a)
    {b : κ → ℂ} (hb : IsTranscendenceBasis ℚ (Sum.elim b a))
    (P : MvPolynomial (κ ⊕ ι) ℤ)
    (d : κ →₀ ℕ) (hn : (sumRingEquiv ℤ κ ι P).coeff d ≠ 0)
    (e : ℂ ≃ₐ[ℚ] K)
    {R₀ R : ℝ} (thicken : ∀ (Q : MvPolynomial κ K) (d : κ →₀ ℕ) (b : κ → K),
      ∃ x : κ → K, (∀ i, ‖x i‖ ≤ R₀) ∧ ‖Q.coeff d‖ ≤ ‖eval x Q‖ ∧
        ∀ i, b i ∈ (ℚ⟮x i⟯).acl)
    (hR : R₀ ≤ R)
    (s : ι → K) (hs : AlgebraicIndependent ℚ s) (hR' : ∀ i, ‖s i‖ ≤ R) :
    ∃ τ : ℂ ≃ₐ[ℚ] K, τ ∘ a = s ∧ (∀ i, ‖τ (Sum.elim b a i)‖ ≤ R) ∧
      Real.log ‖aeval s ((sumRingEquiv ℤ κ ι P).coeff d)‖ ≤
        Real.log ‖τ (aeval (Sum.elim b a) P)‖ := by
  obtain ⟨g,hσ⟩ := Fields.exists_auto_ai (ha.map' (f := e.toAlgHom) e.injective) hs
  let σ := e.trans g
  change ∀ i, σ (a i) = s i at hσ
  obtain ⟨x,hx,hle,hb'⟩ := thicken
    (MvPolynomial.map (aeval s).toRingHom (sumRingEquiv ℤ κ ι P)) d (σ ∘ b)
  obtain ⟨τ,hτ⟩ := point_conjugacy hb σ (Sum.elim x s) (fun
    | .inl i => hb' i
    | .inr i => by
      simpa [hσ] using le_acl _ (mem_adjoin_simple_self ℚ (s i)))
  refine ⟨τ, funext fun i => hτ (.inr i), fun i => ?_, ?_⟩
  · rw [hτ]
    cases i with
    | inl i => exact (hx i).trans hR
    | inr i => exact hR' i
  have := IsScalarTower.of_algebraMap_eq (fun x => RingHom.congr_fun
    (Subsingleton.elim (algebraMap ℤ K) ((algebraMap ℚ K).comp (algebraMap ℤ ℚ))) x)
  have hs' : AlgebraicIndependent ℤ s := hs.restrictScalars (Int.cast_injective (α := ℚ))
  rw [coeff_map_apply, sum_eval P x s τ hτ] at hle
  exact Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff _ hs').mpr hn)) hle

end

/-- Lift an ultrametric bound to nearby points. -/
public lemma unit_near {x y : ℂ_[p]} (h : ‖x‖ ≤ 1) (e : dist y x ≤ 1) : ‖y‖ ≤ 1 := by
  rw [← dist_zero_right] at h ⊢
  exact (IsUltrametricDist.dist_triangle_max ..).trans (max_le e h)

open Filter Topology in
lemma thicken (P : MvPolynomial ι ℂ_[p]) (d : ι →₀ ℕ) (b : ι → ℂ_[p]) :
    ∃ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) ∧ ‖P.coeff d‖ ≤ ‖eval x P‖ ∧
      ∀ i, b i ∈ (ℚ⟮x i⟯).acl := by
  obtain ⟨z,hz,h⟩ := peak P
  -- Perturb to a point congruent to b modulo algebraic numbers.
  let j : qbar →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  have hd : DenseRange j := Arith.Local.denseRange_qbar_cp j.toRingHom
  choose u hu using fun (n : ℕ) i =>
    hd.exists_dist_lt (z i - b i) (show (0:ℝ) < 1 / (n + 1) by positivity)
  let y n i := j (u n i) + b i
  have he n i : dist (y n i) (z i) ≤ 1 / (n + 1 : ℝ) := by
    simpa only [sub_add_cancel] using (dist_add_right (j (u n i)) (z i - b i) (b i)).trans_le
      (by rw [dist_comm]; exact (hu n i).le)
  have hy : Tendsto y atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ => dist_nonneg) (fun n => he n i)
        tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ : ∃ n, ‖eval z P‖ ≤ ‖eval (y n) P‖ := by
    rcases (norm_nonneg (eval z P)).eq_or_lt with e | e
    · exact ⟨0,e ▸ norm_nonneg _⟩
    have hc := P.continuous_eval.continuousAt.tendsto.comp hy
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hc _ e).exists
    rw [dist_comm] at hn
    refine ⟨n,?_⟩
    by_contra! hl
    rw [← dist_zero_right] at hl
    apply lt_irrefl ‖eval z P‖
    exact (dist_zero_right _).symm.trans_lt <|
      (IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt hn hl)
  refine ⟨y n,fun i => unit_near (hz i) <| (he n i).trans
    (div_le_self zero_le_one (le_add_of_nonneg_left <| Nat.cast_nonneg _)),
    (h d).trans hn, fun i => ?_⟩
  have hm := le_acl _ (mem_adjoin_simple_self ℚ (y n i))
  have hj : IsAlgebraic ℚ (j (u n i)) :=
    (Algebra.IsAlgebraic.isAlgebraic _).algHom j
  simpa [y] using sub_mem hm (mem_acl.mpr (hj.tower_top _))

lemma window {m : ℕ} {x : Fin m → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
    (ha : AlgebraicIndependent ℚ x) (e : PadicAlgEquiv p)
    {r R θ : ℝ} (hr : r ≤ 1) (hR : 1 ≤ R) (hf : 0 ≤ θ) (ht : Test x r R θ) :
    Nonempty (Window (e.symm ∘ x) (ball x r) (R + 1) θ) := by
  let a := e.symm ∘ x
  have ai : AlgebraicIndependent ℚ a :=
    ha.map' (f := e.symm.toAlgHom) e.symm.injective
  obtain ⟨T,hT⟩ := exists_tb_sum ai
  have hb : IsTranscendenceBasis ℚ (Sum.elim ((↑) : T → ℂ) a) := by
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm ..) ?_).mpr hT
    funext i
    cases i <;> rfl
  have hC : R + 1 ≤ Real.exp (R + 1) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine ⟨⟨by linarith only [hR], hf, _, _, hb,
    Set.range_subset_iff.mpr (fun i => ⟨.inr i,rfl⟩), fun P hP => ?_⟩⟩
  obtain ⟨d,hd⟩ := support_nonempty.mpr
    (show sumRingEquiv ℤ _ _ P ≠ 0 by simpa)
  have hn := mem_support_iff.mp hd
  obtain ⟨s,hs,asi,u,hu,aui,h⟩ := ht _ hn
  obtain ⟨τ,hτ,bτ,lτ⟩ := extend_test ai hb P d hn e thicken le_rfl s asi
    (fun i => unit_near (hx i) <|
      (dist_le_pi_dist ..).trans ((mem_ball.mp hs).le.trans hr))
  obtain ⟨σ,_,bσ,lσ⟩ := extend_test ai hb P d hn (.refl ..) Places.Window.thicken
    (by linarith only [hC,hR] : 2 ≤ Real.exp (R + 1)) u aui (fun i =>
      (norm_le_pi_norm _ _).trans ((mem_ball_zero_iff.mp hu).le.trans
        ((le_add_of_nonneg_right zero_le_one).trans hC)))
  exact ⟨σ,τ,bσ,bτ,hτ.symm ▸ hs,
    h.trans (add_le_add (mul_le_mul_of_nonneg_left lτ hf) lσ)⟩

lemma adjoin_detect {R : Type} [CommRing R] [UniqueFactorizationMonoid R]
    (i : R →+* ℂ) (hi : Function.Injective i)
    {b : ι → ℂ} (hb : ∀ j, b j ∈ Set.range i)
    {z : ℂ} (hz : z ∈ adjoin ℚ (Set.range b))
    (test : ∀ v : FinitePlace, (∀ r, v.abv (i r) ≤ 1) → v.abv z ≤ 1) :
    ∃ r, i r = z := by
  have := Function.Injective.isDomain i hi
  let f : FractionRing R →+* ℂ := IsFractionRing.lift hi
  have feq r : f (algebraMap R _ r) = i r := IsFractionRing.lift_algebraMap hi r
  let K : IntermediateField ℚ ℂ := f.fieldRange.toIntermediateField
    (fun q => by rw [eq_ratCast]; exact ⟨_, map_ratCast f q⟩)
  have le : adjoin ℚ (Set.range b) ≤ K :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr (fun j =>
      let ⟨_,e⟩ := hb j; ⟨_,(feq _).trans e⟩))
  obtain ⟨z',rfl⟩ := le hz
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R z'
  have ny : y ≠ 0 := nonZeroDivisors.ne_zero hy
  refine ratio_range i hi _ x y ny ?_ test
  rw [map_div₀, feq, feq, div_mul_cancel₀ _ ((map_ne_zero_iff i hi).mpr ny)]

lemma poly_away {b : ι → ℂ} (ai : AlgebraicIndependent ℚ b)
    {z : ℂ} (hz : z ∈ adjoin ℚ (Set.range b))
    (test : ∀ v : FinitePlace, v.abv p = 1 → (∀ j, v.abv (b j) ≤ 1) → v.abv z ≤ 1) :
    ∃ (n : ℕ) (P : MvPolynomial ι ℤ), z * (p : ℂ) ^ n = aeval b P := by
  let R := MvPolynomial ι ℤ
  let i : R →+* ℂ := (aeval b).toRingHom
  have hi : Function.Injective i := ai.restrictScalars (Int.cast_injective (α := ℚ))
  have hp : IsUnit (i p) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let S := Localization.Away (p : R)
  let f : S →+* ℂ := IsLocalization.Away.lift (p : R) hp
  have hf r : f (algebraMap R S r) = i r := IsLocalization.Away.lift_eq (p : R) hp r
  have inj : Function.Injective f :=
    (IsLocalization.lift_injective_iff ..).mpr fun x y =>
      ⟨fun h => by rw [←hf, ←hf, h], fun h => congrArg _ (hi h)⟩
  have hb j : f (algebraMap R S (X j)) = b j := (hf _).trans (aeval_X ..)
  have stest (v : FinitePlace) (h : ∀ r, v.abv (f r) ≤ 1) : v.abv z ≤ 1 := by
    refine test v ?_ fun j => by rw [←hb]; exact h _
    have hu : IsUnit (p : S) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := S) (p : R)
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
    rw [← map_natCast f]
    refine le_antisymm (h _) ?_
    have q := mul_le_of_le_one_right (v.abv.nonneg (f p)) (h r)
    rwa [← map_mul, ← map_mul, hr, map_one, map_one] at q
  obtain ⟨r,rfl⟩ := adjoin_detect f inj (fun j => ⟨_,hb j⟩) hz stest
  obtain ⟨n,P,e⟩ := IsLocalization.Away.surj (p : R) r
  refine ⟨n,P,?_⟩
  apply_fun f at e
  rwa [hf, map_mul, map_pow, map_natCast, map_natCast] at e

lemma poly_split {b : ι → ℂ} (tb : IsTranscendenceBasis ℚ b) (e : PadicAlgEquiv p)
    {z : ℂ} (hz : z ∈ adjoin ℚ (Set.range b))
    (test : ∀ v : FinitePlace, v.abv p = 1 → (∀ j, v.abv (b j) ≤ 1) → v.abv z ≤ 1)
    (paid : ∀ τ : PadicAlgEquiv p, (∀ j, ‖τ (b j)‖ ≤ 1) → ‖τ z‖ ≤ 1) :
    ∃ P : MvPolynomial ι ℤ, aeval b P = z := by
  obtain ⟨n,P,h⟩ := poly_away tb.1 hz test
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  suffices C ((p : ℤ)^n) ∣ P by
    obtain ⟨Q,rfl⟩ := this
    rw [map_pow, map_natCast, map_mul, map_pow, map_natCast] at h
    exact ⟨Q,mul_left_cancel₀ (pow_ne_zero _ hp) (h.symm.trans (mul_comm ..))⟩
  refine (C_dvd_iff_dvd_coeff ..).mpr fun d => ?_
  obtain ⟨x,hx,hle,hb⟩ := thicken
    (MvPolynomial.map (algebraMap ℤ ℂ_[p]) P) d (e ∘ b)
  obtain ⟨τ,hτ⟩ := point_conjugacy tb e x hb
  have l := paid τ (fun j => by rw [hτ]; exact hx j)
  let t := τ.toAlgHom.restrictScalars ℤ
  have ex : aeval x P = τ (aeval b P) := by
    rw [← show (fun j => t (b j)) = x from funext hτ, ← comp_aeval]
    rfl
  rw [coeff_map_apply, eq_intCast, eval_map, ← aeval_def, ex, ← h, map_mul,
    map_pow, map_natCast, norm_mul, norm_pow] at hle
  apply (Padic.norm_int_le_pow_iff_dvd ..).mp
  rw [← norm_algebraMap' ℂ_[p], map_intCast]
  refine (hle.trans (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) l)).trans_eq ?_
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  simp

/-! ## The three-way split -/

inductive Split (p : ℕ) [Fact p.Prime]
  | arch (σ : Arch)
  | paid (τ : PadicAlgEquiv p)
  | unpaid (v : AwayFinitePlace p)

namespace Split

def π : Split p → Place
  | .arch σ => .arch σ
  | .paid τ => padicPlace τ
  | .unpaid v => awayPlace v

def archLift : (Arch → ℝ) →ₗ[ℝ] Split p → ℝ where
  toFun f
    | .arch v => f v
    | .paid _ => 0
    | .unpaid _ => 0
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

lemma archLight {f : Arch → ℝ} (h : ArchLogBounded f) :
    LogBoundedOn π (archLift (p := p) f) := by
  obtain ⟨g,hg,nn,le⟩ := h.exists_global
  exact (hg.comp π).mono_abs fun
    | .arch v => le v
    | .paid _ => (abs_zero).trans_le (nn _)
    | .unpaid _ => (abs_zero).trans_le (nn _)

def paidLift : (PadicAlgEquiv p → ℝ) →ₗ[ℝ] Split p → ℝ where
  toFun f
    | .arch _ => 0
    | .paid v => f v
    | .unpaid _ => 0
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

lemma paidLight {f : PadicAlgEquiv p → ℝ} (h : PadicLogBounded f) :
    LogBoundedOn π (paidLift (p := p) f) := by
  obtain ⟨g,hg,nn,le⟩ := h.exists_global
  exact (hg.comp π).mono_abs fun
    | .arch _ => (abs_zero).trans_le (nn _)
    | .paid v => le v
    | .unpaid _ => (abs_zero).trans_le (nn _)

def unpaidLift : (AwayFinitePlace p → ℝ) →ₗ[ℝ] Split p → ℝ where
  toFun f
    | .arch _ => 0
    | .paid _ => 0
    | .unpaid v => f v
  map_add' f g := by funext v; cases v <;> simp
  map_smul' r f := by funext v; cases v <;> simp

lemma unpaidLight {f : AwayFinitePlace p → ℝ} (h : AwayLogBounded f) :
    LogBoundedOn π (unpaidLift (p := p) f) := by
  obtain ⟨g,hg,nn,le⟩ := h.exists_global
  exact (hg.comp π).mono_abs fun
    | .arch _ => (abs_zero).trans_le (nn _)
    | .paid _ => (abs_zero).trans_le (nn _)
    | .unpaid v => le v

lemma install (M : (Split p → ℝ) →ₗ[ℝ] ℝ) (hM : M (fun i => i.π.a) = 1)
    (hp : ∀ {f}, LogBoundedOn π f → (∀ v, 0 ≤ f v) → 0 ≤ M f)
    (hl : ∀ x : ℂ, 0 ≤ M (fun i => i.π.log x)) :
    ∃ μ : Law p, (∀ f, μ.toLaw.mean f = M (f ∘ π)) ∧
      ∀ f, μ.paid f = M (paidLift f) := by
  let A := M.comp archLift
  let B := M.comp paidLift
  let F := M.comp unpaidLift
  have e (f : Split p → ℝ) :
      A (f ∘ arch) + (B (f ∘ paid) + F (f ∘ unpaid)) = M f := by
    simp only [A, B, F, LinearMap.comp_apply, ← map_add]
    congr 1
    funext v
    cases v <;> simp [archLift, paidLift, unpaidLift]
  refine ⟨⟨A,B,F, ?_, ?_, ?_, ?_, ?_⟩, fun f => e (f ∘ π), fun _ => rfl⟩
  · exact fun hf h => hp (archLight hf)
      (by rintro (_|_|_) <;> first | exact le_rfl | exact h _)
  · exact fun hf h => hp (paidLight hf)
      (by rintro (_|_|_) <;> first | exact le_rfl | exact h _)
  · exact fun hf h => hp (unpaidLight hf)
      (by rintro (_|_|_) <;> first | exact le_rfl | exact h _)
  · convert hM using 1
    simp only [A, LinearMap.comp_apply]
    congr 1
    funext i
    cases i <;> rfl
  · intro x
    refine (e (fun i => i.π.log x)).trans (le_antisymm ?_ (hl x))
    simpa [mean_neg] using hl x⁻¹

def twist (g : Arch) : Split p → Split p
  | .arch σ => .arch (σ * g)
  | .paid σ => .paid (g.trans σ)
  | .unpaid w => .unpaid ⟨{
    abv := w.val.abv.comp (f := g.toAlgHom.toRingHom) g.injective
    nonarch := fun x y => by
      change w.val.abv (g (x+y)) ≤ _
      rw [map_add]
      exact w.val.nonarch ..
    nontriv := by
      obtain ⟨z,hz⟩ := w.val.nontriv
      obtain ⟨x,rfl⟩ := g.surjective z
      exact ⟨x,hz⟩ }, by change w.val.abv (g p) = 1; rw [map_natCast, w.property]⟩

@[simp] lemma twist_abv (v : Split p) (g : Arch) (x : ℂ) :
    (v.twist g).π.abv x = v.π.abv (g x) := by cases v <;> rfl

@[simp] lemma twist_log (v : Split p) (g : Arch) (x : ℂ) :
    (v.twist g).π.log x = v.π.log (g x) := by simp [Place.log]

@[simp] lemma twist_a (v : Split p) (g : Arch) :
    (v.twist g).π.a = v.π.a := by cases v <;> rfl

lemma log_prod (v : Split p) {D : Type} [Fintype D] {f : D → ℂ} (hf : ∀ i, f i ≠ 0) :
    v.π.log (∏ i, f i) = ∑ i, v.π.log (f i) := by
  simp only [Place.log, map_prod]
  exact Real.log_prod (fun i _ => (v.π.abv.pos (hf i)).ne')

end Split

/-! ## Consistency

Picture instructions at each place (also requiring the tight
bounds Box on all variables), with a bit r that can be 1 only at
a paid place realizing our target. We want average r = θ.
We establish an additive consistency condition: if
`log x + t(r - θ a) ≤ c a` holds for all allowed instructions
(`x` nonzero, `a` the arch indicator), then c is nonnegative.
Project down to the rational function field by taking a norm.
The resulting z is small at all allowed paid and unpaid places
(by r = 0), hence an integer polynomial. Now apply the test,
using r = 1 for the paid place.
-/

namespace Window

open Split

variable {a : ι → ℂ} {B : Set (ι → ℂ_[p])} {C θ : ℝ}
  (W : Window a B C θ)

def Allows (v : Split p) (r : ℝ) : Prop :=
  Box W.b C v.π ∧ (r = 0 ∨ ∃ σ, r = 1 ∧ v = .paid σ ∧ (σ ∘ a) ∈ B)

lemma twist {v r} (h : W.Allows v r) (g : Arch) (hg : ∀ i, g (W.b i) = W.b i) :
    W.Allows (v.twist g) r := by
  refine ⟨fun i => by simpa [hg] using h.1 i, ?_⟩
  rcases h.2 with h|⟨σ,rfl,rfl,hσ⟩
  · exact Or.inl h
  refine Or.inr ⟨g.trans σ,rfl,rfl, ?_⟩
  have e : (g.trans σ) ∘ a = σ ∘ a := by
    funext i
    obtain ⟨j,hj⟩ := W.sub (Set.mem_range_self i)
    simp only [Function.comp_apply, AlgEquiv.trans_apply, ← hj, hg]
  rwa [e]

-- Taking a norm to descend an obstruction
lemma conjugates (x : ℂ) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (g : D → Arch),
      (∀ d i, g d (W.b i) = W.b i) ∧
      (∏ d, g d x) ∈ adjoin ℚ (Set.range W.b) := by
  let K := adjoin ℚ (Set.range W.b)
  have : Algebra.IsAlgebraic K ℂ := W.tb.isAlgebraic_field
  let L := K⟮x⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let D := L →ₐ[K] ℂ
  choose g hg using fun d : D => Fields.exists_extend_adjoin (Set.finite_singleton x) d
  refine ⟨D, inferInstance, ⟨L.val⟩, fun d => (g d).restrictScalars ℚ, fun d i => ?_, ?_⟩
  · exact (g d).commutes ⟨_, subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  · let y : L := ⟨x, mem_adjoin_simple_self K x⟩
    have en : (Algebra.norm K y : ℂ) = ∏ d, g d x :=
      (Algebra.norm_eq_prod_embeddings K ℂ y).trans
        (Finset.prod_congr rfl (fun d _ => (hg d y).symm))
    exact en ▸ (Algebra.norm K y).property

lemma consistent (e : PadicAlgEquiv p) {x : ℂ} (hx : x ≠ 0) {t c : ℝ}
    (h : ∀ v r, W.Allows v r → v.π.log x + t * (r - θ * v.π.a) ≤ c * v.π.a) :
    0 ≤ c := by
  obtain ⟨D,_,_,g,hg,mem⟩ := W.conjugates x
  let z := ∏ d, g d x
  have gn (d) : g d x ≠ 0 := (map_ne_zero _).mpr hx
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d _ => gn d)
  let N : ℝ := Fintype.card D
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have bound v r (hw : W.Allows v r) :
      v.π.log z ≤ N * (c * v.π.a - t * (r - θ * v.π.a)) := by
    rw [v.log_prod gn]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun d _ => ?_)).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
    exact le_sub_iff_add_le.mpr (by simpa using h _ _ (W.twist hw _ (hg d)))
  have test (v : Split p) (ha : v.π.a = 0) (hv : ∀ i, v.π.abv (W.b i) ≤ 1) :
      v.π.abv z ≤ 1 := by
    have hw : W.Allows v 0 := ⟨fun i => by simpa [ha] using hv i, Or.inl rfl⟩
    simpa [ha] using (v.π.abv_le_exp_iff nz _).mpr (bound _ _ hw)
  obtain ⟨P,hP⟩ := poly_split W.tb e mem (fun v h => test (.unpaid ⟨v,h⟩) rfl)
    (fun τ => test (.paid τ) rfl)
  have pne : P ≠ 0 := by rintro rfl; exact nz (hP.symm.trans (map_zero _))
  obtain ⟨σ,τ,hσ,hτ,near,high⟩ := W.test P pne
  rw [hP] at high
  have hs : W.Allows (.arch σ) 0 :=
    ⟨fun i => by simpa [π] using hσ i, Or.inl rfl⟩
  have ht : W.Allows (.paid τ) 1 :=
    ⟨fun i => show ‖τ (W.b i)‖ ≤ Real.exp (C * 0) by simpa using hτ i,
       Or.inr ⟨τ,rfl,rfl,near⟩⟩
  refine nonneg_of_mul_nonneg_right ?_ pos
  refine (high.trans (add_le_add
    (mul_le_mul_of_nonneg_left (bound _ _ ht) W.frac) (bound _ _ hs))).trans_eq ?_
  simp only [π, padicPlace, Place.a_fin, Place.a_arch]
  ring

/-! ## Spreading

Now use the extension theorem from the archimedean proof.
We formulate the consistency condition taking into account
spreading by a list of twists g (fixing old variables).
We request positivity on a function f if its sum over
twists dominates `log x + t(r - θ a)` as above. This is
consistent (no such request for `f = -a`) by what we
just proved. The requests include

* all functions nonnegative on the box (for old variables);
* logs (their sum over twists is itself a log);
* bounds (by multiples of a) on absolute logs — by the box
  order unit lemma;
* mass payments on events catching at least one twist for
  each paid place realizing our target (the sum of the
  indicators dominates r).
-/

include W in
theorem spread (e : PadicAlgEquiv p) {J : Type} [Fintype J] [Nonempty J] (g : J → Arch)
    (hg : ∀ j i, g j (a i) = a i) :
    ∃ μ : Law p, Supports μ.toLaw a C ∧
      ∀ T : Set (PadicAlgEquiv p), (∀ σ : PadicAlgEquiv p, (σ ∘ a) ∈ B → ∃ j, (g j).trans σ ∈ T) →
        θ / Fintype.card J ≤ μ.mass T := by
  let N : ℝ := Fintype.card J
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos

  let ok (f : Split p → ℝ) :=
    ∃ x : ℂ, x ≠ 0 ∧ ∃ t, ∀ v r, W.Allows v r →
      v.π.log x + t * (r - θ * v.π.a) ≤ ∑ j, f (v.twist (g j))
  have nonneg {f} (h : ∀ v : Split p, Box a C v.π → 0 ≤ f v) : ok f := by
    refine ⟨1,one_ne_zero,0, fun v r hw => ?_⟩
    rw [Place.log_one, zero_mul, zero_add]
    refine Finset.sum_nonneg fun j _ => h _ (fun i => ?_)
    rw [twist_a, twist_abv, hg]
    obtain ⟨k,hk⟩ := W.sub (Set.mem_range_self i)
    rw [← hk]
    exact hw.1 k
  have add {f f'} : ok f → ok f' → ok (fun v => f v + f' v) := by
    rintro ⟨x,hx,t,h⟩ ⟨y,hy,u,h'⟩
    refine ⟨x*y,mul_ne_zero hx hy,t+u,fun v r hw => ?_⟩
    rw [Place.log_mul _ hx hy, add_mul, add_add_add_comm, Finset.sum_add_distrib]
    exact add_le_add (h _ _ hw) (h' _ _ hw)
  have log (x : ℂ) : ok (fun v => v.π.log x) := by
    by_cases hx : x = 0
    · exact nonneg (f := fun v => v.π.log x) (fun _ _ => by simp [hx])
    have n (j) : g j x ≠ 0 := (map_ne_zero _).mpr hx
    refine ⟨∏ j, g j x, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v _ _ => ?_⟩
    simp [v.log_prod n]
  have bound (x : ℂ) : ∃ c, ok (fun v => c * v.π.a - |v.π.log x|) := by
    choose c y n h using fun j => Box.order_unit W.tb W.cost (g j x)
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    refine ⟨d,∏ j, y j, Finset.prod_ne_zero_iff.mpr (fun j _ => n j), 0, fun v r hw => ?_⟩
    rw [zero_mul,add_zero,v.log_prod n]
    refine Finset.sum_le_sum fun j _ => (h j v.π hw.1).trans ?_
    simp only [twist_a, twist_log]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right
      (hd (Set.mem_range_self j)) v.π.a_nonneg) _
  have con : ¬ ok (fun v => -v.π.a) := by
    rintro ⟨x,hx,t,h⟩
    refine (neg_neg_of_pos pos).not_ge (W.consistent e hx (t := t) ?_)
    intro v r hw
    simpa [N] using h v r hw
  obtain ⟨M,one,hμ⟩ := extension π ok (fun h => nonneg (fun v _ => h v)) add bound con
  obtain ⟨μ,eqμ,eqpaid⟩ := install M one
    (fun hf h => hμ hf (nonneg (fun v _ => h v)))
    (fun x => hμ (.log x) (log x))
  refine ⟨μ, fun {f} hf h => ?_, fun T hT => ?_⟩
  · rw [eqμ]
    exact hμ (hf.comp π) (nonneg (fun _ => h _))

  let f := paidLift (T.indicator (fun _ => 1))
  have hf : LogBoundedOn π f := paidLight ((PadicLogBounded.const _).indicator T)
  have fn (v) : 0 ≤ f v := by
    cases v with
    | paid σ =>
      change 0 ≤ T.indicator (fun _ => 1) σ
      by_cases e : σ ∈ T <;> simp [e]
    | arch | unpaid => exact le_rfl
  suffices ok (fun v => f v - θ/N * v.π.a) by
    rw [Law.mass, eqpaid]
    simpa [mean_sub, mean_const_mul, f, one, N] using
      hμ (hf.sub (.const_mul _ .a)) this
  refine ⟨1,one_ne_zero,1,fun v r hw => ?_⟩
  rw [Place.log_one, zero_add, one_mul, Finset.sum_sub_distrib]
  simp only [twist_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne', sub_le_sub_iff_right]
  rcases hw.2 with rfl|⟨σ,rfl,rfl,h⟩
  · exact Finset.sum_nonneg (fun _ _ => fn _)
  obtain ⟨j,hj⟩ := hT σ h
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => fn _) (Finset.mem_univ j))
  exact (T.indicator_of_mem hj (fun _ => (1:ℝ))).ge

end Window

/-- If precomposing with one of the given automorphisms realizes an event at each
embedding in the ball, a split product-formula law gives the event mass at
least `θ` divided by the number of automorphisms. -/
public theorem spread {m : ℕ} {x : Fin m → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
    (ha : AlgebraicIndependent ℚ x) (e : PadicAlgEquiv p)
    {r R θ : ℝ} (hr : r ≤ 1) (hR : 1 ≤ R) (hf : 0 ≤ θ) (ht : Test x r R θ)
    {J : Type} [Fintype J] [Nonempty J] (g : J → Arch)
    (hg : ∀ j i, g j (e.symm (x i)) = e.symm (x i)) :
    ∃ μ : Law p, Supports μ.toLaw (e.symm ∘ x) (R + 1) ∧
      ∀ T : Set (PadicAlgEquiv p),
        (∀ σ : PadicAlgEquiv p, (σ ∘ e.symm ∘ x) ∈ ball x r → ∃ j, (g j).trans σ ∈ T) →
        θ / Fintype.card J ≤ μ.mass T := by
  obtain ⟨W⟩ := window hx ha e hr hR hf ht
  exact W.spread e g hg

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
