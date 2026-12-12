module

public import OAI.NumberTheory.Transcendence.Curves.RCost.StandardTrace
public import OAI.NumberTheory.Transcendence.MumfordTate.F.FAppend
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteLaws
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Curves.RCost.DetCost
public import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
import OAI.NumberTheory.Transcendence.Curves.RCost.TraceSplit
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
import OAI.NumberTheory.Transcendence.MumfordTate.F.UnramModel
import OAI.NumberTheory.Transcendence.Curves.Cover.Branch
import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield
import Mathlib.RingTheory.Unramified.Finite

/-!
# Integral trace detection; global short twist cost

A good étale model is enough for lossless detection of the spectral
norm by trace tests. The ordinary fiber used here for this low-loss
statement is the one at the Gauss point (not a fixed algebraic fiber).
There we have the model algebra, separable over the unit ball.

Also a local determinant descent lemma for the application:
`compare_tests`.

Putting this together with the geometric determinant height estimate,
we deduce `short_cost`, at twist deg(denominator)+1, directly
on the spectral gauge over ℚ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.RCost.BoundsArithmetic

open scoped TensorProduct
open Cover Arith MumfordTate.F MumfordTate.L Polynomial

section Diagonal
open Algebra.FormallyUnramified

variable {R S Ω : Type} [CommRing R] [CommRing S] [Algebra R S]
  [NormedField Ω] [IsUltrametricDist Ω]
  {σ : R →+* Ω} [Module.Finite R S]

lemma sol_bound (hσ : ∀ x, ‖σ x‖ ≤ 1) (f : Sol σ S) (x : S) :
    ‖f x‖ ≤ 1 := by
  obtain ⟨P,hP,hx⟩ := IsIntegral.of_finite R x
  apply bound_root hP (τ:=σ) _ (fun _ _ => hσ _)
  have h := congrArg f.toRingHom hx
  rw [hom_eval₂,map_zero,show f.toRingHom.comp (algebraMap R S) = σ from
    RingHom.ext (fun x => f.commutes x)] at h
  exact h

variable [Algebra.FormallyUnramified R S]

/-- Estimate by trace (point-separation with no denominators). -/
lemma detects_sol {I : Type} [Fintype I] {f : I → Sol σ S}
    (hf : Function.Injective f)
    (hσ : ∀ x, ‖σ x‖ ≤ 1) (y : I → Ω) (i : I) :
    ∃ r, ‖y i‖ ≤ ‖∑ j, f j r * y j‖ := by
  classical
  let := σ.toAlgebra
  let F (j) : S →ₐ[R] Ω := ⟨(f j).toRingHom, (f j).commutes⟩
  let L (j) := Algebra.TensorProduct.lift (F i) (F j) (fun _ _ => Commute.all ..)
  have Lt j x z : L j (x ⊗ₜ z) = f i x * f j z :=
    Algebra.TensorProduct.lift_tmul ..
  have diag j : L j (elem R S) = if j = i then 1 else 0 := by
    split
    next h =>
      subst j
      have id (t : S ⊗[R] S) : L i t = f i (Algebra.TensorProduct.lmul' R t) := by
        induction t using TensorProduct.inductionOn with
        | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
        | tmul _ _ => simp [Lt]
      rw [id,lmul_elem,map_one]
    next h =>
      by_contra hne
      apply h
      refine hf (Sol.ext fun x => mul_right_cancel₀ hne ?_)
      simpa [Lt] using congrArg (L j) (one_tmul_mul_elem (R:=R) x)
  by_contra! hlt
  have bad (t : S ⊗[R] S) : ‖∑ j, L j t * y j‖ < ‖y i‖ := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ih ih' =>
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih ih')
    | tmul x z =>
      simp only [Lt, mul_assoc, ← Finset.mul_sum, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sol_bound hσ _ _)).trans_lt (hlt z)
  simpa [diag] using bad (elem R S)

end Diagonal

section Gauss
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω]
  {ι : ℚ →+* Ω} {t : Ω}

lemma gauss_d (ht : IsGauss ι t) (B : Base) :
    ‖B.line.d.eval₂ ι t‖ = 1 := by
  rw [← B.dOver_rat, Base.dOver, eval₂_mul, eval₂_X, norm_mul,
    ht.norm_eq_one, one_mul]
  refine le_antisymm (Gauss.norm_eval_le ht.norm_eq_one.le _ ?_) ?_
  · intro i
    rw [Base.QOver, coeff_map, show algebraMap ℤ ℚ _ = (↑(B.Q.coeff i) : ℚ) from rfl,
      map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one ..
  · simpa only [B.coeff_zero_QOver, map_one, norm_one]
      using ht.norm_coeff_le (B.QOver ℚ) 0

lemma gauss_model (ht : IsGauss ι t) {B : Base} (hu : IsUnit (B.line.d.eval₂ ι t))
    {O : Subring ℚ} (hO : ∀ r : O, ‖ι r‖ ≤ 1) (y : B.Coord O) :
    ‖B.line.eval ι t hu (algebraMap _ _ y)‖ ≤ 1 := by
  have hord : B.Ordinary t := (B.ordinary_iff_line ι _).mpr hu
  let j := ι.comp O.subtype
  have h : (B.line.eval ι t hu).toRingHom.comp (algebraMap (B.Coord O) _) = B.eval j t hord := by
    apply B.coord_ext <;> simp [j, algebraMap_coord_algebraMap, algebraMap_coord_t]
  have hde : ‖(B.dOver O).eval₂ j t‖ = 1 := by
    rw [show j = ι.comp O.subtype from rfl, ← eval₂_map, B.map_dOver, B.dOver_rat]
    exact gauss_d ht _
  obtain ⟨n,P,hP⟩ := IsLocalization.Away.surj (B.dOver O) y
  have e := congrArg (B.eval j t hord) hP
  rw [map_mul, map_pow, B.eval_poly, B.eval_poly] at e
  have hP' : ‖P.eval₂ j t‖ ≤ 1 := by
    rw [show j = ι.comp O.subtype from rfl, ← eval₂_map]
    exact Gauss.norm_eval_le ht.norm_eq_one.le _ (fun i => by rw [coeff_map]; exact hO _)
  rw [← e, norm_mul, norm_pow, hde, one_pow, mul_one, ← h] at hP'
  exact hP'

variable [IsAlgClosed Ω] [SpectralKit]

lemma gauss_test {B : Base} {A : Cover B.line} {I : Type} (F : A.Frame I)
    (ht : IsGauss ι t)
    {O : Subring ℚ} (hO : ∀ r : O, ‖ι r‖ ≤ 1)
    {R : Type} [CommRing R] [Algebra (B.Coord O) R]
    [Algebra.Etale (B.Coord O) R] [Module.Finite (B.Coord O) R]
    {f : R →+* A} (hf : IsChange (algebraMap (B.Coord O) B.line.R) f)
    {x : A} (hx : x ∈ A.reg) (hxpos : 0 < A.spectral ι x) :
    ∃ z ∈ A.reg, A.spectral ι z ≤ 1 ∧
      ∃ i, A.spectral ι x ≤ ‖ι ((A.tracePoly (z * x)).coeff i)‖ := by
  have hd := gauss_d ht B
  have hs := A.isSplitting (norm_ne_zero_iff.mp (hd ▸ one_ne_zero))
  have : Nonempty (A.Fiber ι t) := by
    by_contra h
    exact hxpos.not_ge ((SpectralKit.gauss ht hx le_rfl).mpr (fun q => (h ⟨q⟩).elim))
  obtain ⟨p,hp⟩ := Finite.exists_max (fun p : A.Fiber ι t => ‖p.val x‖)
  have hp' := (SpectralKit.gauss ht hx (norm_nonneg _)).mpr hp
  let e := (A.fiberEquiv t hs.good).trans (hf.sol _)
  have he := gauss_model ht hs.good hO
  obtain ⟨r,hr⟩ := detects_sol e.injective he (fun q => q.val x) p
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg (f r)
  let z := B.line.d^n • f r
  have ev (q : A.Fiber ι t) : q.val z = (B.line.d.eval₂ ι t)^n * e q r := by
    rw [show z = _ from Algebra.smul_def ..,
      map_mul, IsScalarTower.algebraMap_apply _ B.line.R A,
      A.fiber_algebraMap q hs.good, B.line.sol_poly, B.line.eval_t, eval₂_pow]
    rfl
  obtain ⟨i,hi⟩ := ht.norm_eval_eq_coeff (A.tracePoly (z * x))
  refine ⟨z,hn,(SpectralKit.gauss ht hn zero_le_one).mpr (fun q => ?_),i,?_⟩
  · rw [ev,norm_mul,norm_pow,hd,one_pow,one_mul]
    exact sol_bound he _ _
  · have h := hs.trace (z * x)
    rw [← F.eval₂_tracePoly _ (A.reg.mul_mem hn hx), B.line.eval_t] at h
    rw [← hi, h]
    simpa only [map_mul, ev, mul_assoc, ← Finset.mul_sum, norm_mul, norm_pow,
      hd, one_pow, one_mul] using hp'.trans hr

end Gauss

attribute [local instance] primes_fact

section
variable [SpectralKit] {B : Base} {A : Cover B.line} {I : Type}

/-- Exact detection from a good model. -/
lemma detects_one (F : A.Frame I) {p : ℕ} [Fact p.Prime] (v : PPlace ℚ p)
    (hgood : GoodModel B A p) (n : ℕ) :
    Detects A n v.place 1 := by
  obtain ⟨Ω,_,_,_,_,ι,t,hι,ht⟩ :=
    Gauss.exists_isGauss v.place.abv v.val.isNonarchimedean
  have := completedAt.isUltrametricDist
    (show v.place.base ≠ none from Place.not_isInf_fin v.val)
  have he {x} (hx : x ∈ A.reg) : A.spectral (inc v.place) x = A.spectral ι x :=
    (SpectralKit.finite ..).congr (SpectralKit.finite ..) (fun r => (norm_inc _ _).trans (hι r).symm) hx
  apply detects_of_pos
  intro x hx
  rw [g,he x.prop.1] at hx
  obtain ⟨O,ho,R,_,_,_,_,e⟩ := hgood
  have hO (r : O) : ‖ι r‖ ≤ 1 := by
    rw [hι]
    exact le_trans (show v.place.abv r.val ≤ ‖(r.val : ℚ_[p])‖ from
      by simpa using (v.abv_ratCast r).le) (norm_padic_le_one_subring O ho _)
  obtain ⟨z,hz,hz',i,hi⟩ := gauss_test F ht hO
    ((IsChange.ofEquiv e.some).comp (IsChange.tensor ..)) x.prop.1 hx
  exact ⟨z,hz,(he hz).trans_le hz',i, by rwa [one_mul, g, he x.prop.1, test_def, ← hι]⟩
end

open Gauge Real

/-- An auxiliary bound logarithmic in a parameter (esp. cover degree). -/
def shape (d : ℕ) : ℝ := 1 + log (d+d+2)

lemma one_le_shape (d : ℕ) : 1 ≤ shape d :=
  le_add_of_nonneg_right (log_nonneg (by linarith))

lemma shape_nonneg (d : ℕ) : 0 ≤ shape d :=
  zero_le_one.trans (one_le_shape d)

lemma le_shape (d : ℕ) : log (d+d+2) ≤ shape d :=
  le_add_of_nonneg_left zero_le_one

lemma plus_le_shape (d : ℕ) : log (d+1) ≤ shape d :=
  (log_le_log (by positivity) (by linarith : (d:ℝ)+1 ≤ d+d+2)).trans (le_shape _)

lemma prod_le_shape {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    log (r*d+1) ≤ (log (r+1)+1) * shape d := by
  have hl := log_nonneg (by linarith : 1 ≤ r+1)
  calc
    _ ≤ log ((r+1)*(d+1)) := log_le_log (by positivity) (by linarith)
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity), add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_right hl (one_le_shape _)) (plus_le_shape _)

open scoped Classical

def Exceptional (bad : Set ℕ) (v : Place ℚ) : Prop :=
  v.base ∈ insert none (some '' ((fun q : Nat.Primes => q.val) ⁻¹' bad))

lemma exceptional_finite {bad : Set ℕ} (hb : bad.Finite) :
    Set.Finite {v | Exceptional bad v} := by
  exact (((hb.preimage Subtype.val_injective.injOn).image some).insert none).preimage'
    (fun b _ => Place.finite_base _ _)

/-- The fixed bad-place allowance (at short twist n; also pays
rounding at other twists). -/
def allow (bad : Set ℕ) (n : ℕ) (v : Place ℚ) : ℝ :=
  if Exceptional bad v then 4 + log 2 + log (gap v) + log (n+1) else 0

lemma allow_light {bad : Set ℕ} (hb : bad.Finite) (n : ℕ) :
    Light (allow bad n) := by
  apply (exceptional_finite hb).subset
  intro v hv
  exact by_contra fun h => hv (ite_eq_right h)

lemma gap_le_allow {bad : Set ℕ} {v : Place ℚ} (he : Exceptional bad v) (n : ℕ) :
    log (gap v) ≤ allow bad n v := by
  rw [allow, ite_eq_left he]
  linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num), log_nonneg (show (1:ℝ) ≤ n+1 by linarith)]

lemma allow_nonneg (bad : Set ℕ) (n : ℕ) (v : Place ℚ) : 0 ≤ allow bad n v := by
  by_cases he : Exceptional bad v
  · exact (log_nonneg (one_lt_gap v).le).trans (gap_le_allow he n)
  · simp [allow,he]

abbrev GoodOutside (bad : Set ℕ) {B : Base} (A : Cover B.line) : Prop :=
  ∀ q : Nat.Primes, q.val ∉ bad → GoodModel B A q.val

section
variable [SpectralKit] {B : Base} {bad : Set ℕ} {A : Cover B.line} {I : Type}
  (F : A.Frame I) (hgood : GoodOutside bad A)
include F hgood

lemma detects_of_not {v : Place ℚ} (hv : ¬Exceptional bad v) (n : ℕ) :
    Detects A n v 1 := by
  cases v with
  | inf _ => exact (hv (Or.inl rfl)).elim
  | fin w =>
    exact detects_one F (p:=w.resPrime.val) ⟨w,rfl⟩
      (hgood w.resPrime (fun h => hv (Or.inr ⟨_,h,rfl⟩))) n

lemma detects_allow (v : Place ℚ) (n : ℕ) :
    Detects A n v (exp (shape A.deg * allow bad n v)) := by
  by_cases hv : Exceptional bad v
  · refine (detects F v n).mono ?_
    have := one_lt_gap v
    rw [← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, allow, ite_eq_left hv]
    have hl : 0 ≤ log 2 + log (gap v) + log (n+1) :=
      add_nonneg (add_nonneg (log_nonneg (by norm_num)) (log_nonneg this.le))
        (log_nonneg (by linarith))
    push_cast
    linarith [le_mul_of_one_le_left hl (one_le_shape A.deg), plus_le_shape A.deg]
  · simpa [allow,hv] using detects_of_not F hgood hv n

lemma rounds_g (hb : bad.Finite) (n n' : ℕ) :
    Rounds (g A n) (allow bad n') where
  light := allow_light hb _
  nonneg := allow_nonneg _ _
  up v hv x := by
    by_cases he : Exceptional bad v
    · obtain ⟨q,h,h'⟩ := round_up v (g_seminorm.nonneg x)
      exact ⟨q,h,h'.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((le_exp_log _).trans (exp_le_exp.mpr (gap_le_allow he _))) (g_seminorm.nonneg _))⟩
    · obtain ⟨q,h⟩ := exact_detect_round (detects_of_not F hgood he n) hv x
      exact ⟨q,h.ge,by simp [h,allow,he]⟩

end

section Determinant

open Module

variable {P K : Type} [Field K] [System P K]
variable {V : Type} [AddCommGroup V] [Module K V] {v : P} {g : V → ℝ}

private lemma triang_aux (hg : IsGauge v g)
    {r : ℕ} (b : Basis (Fin r) K V) (R : Dual K V → Prop) (c : ℝ)
    (h : ∀ x, ∃ f, R f ∧ g x ≤ exp c * abv v (f x))
    (n : ℕ) (hn : n ≤ r) :
    ∃ (x : Fin r → V) (f : Fin r → Dual K V),
      (∀ i, i.val < n → R (f i) ∧ f i (x i) ≠ 0 ∧ g (x i) ≤ exp c * abv v (f i (x i))) ∧
      (∀ i j, i < j → j.val < n → f i (x j) = 0) := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih =>
    obtain ⟨x,f,hx,h0⟩ := ih (by omega)
    let t : Fin r := ⟨n, hn⟩
    have ht : t.val = n := rfl
    have := Module.Finite.of_basis b
    let l := LinearMap.pi (fun i : Fin n => f (Fin.castLE (by omega) i))
    have hk : LinearMap.ker l ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simpa [finrank_eq_card_basis b] using (show n < r from hn)
    obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    obtain ⟨e,he,hye⟩ := h y
    have he' : e y ≠ 0 := by
      intro h0
      rw [h0,map_zero,mul_zero] at hye
      exact (hg.pos hy').not_ge hye
    refine ⟨Function.update x t y, Function.update f t e, ?_, ?_⟩
    · intro i hi
      by_cases hit : i = t
      · rw [hit, Function.update_self, Function.update_self]
        exact ⟨he,he',hye⟩
      rw [Function.update_of_ne hit, Function.update_of_ne hit]
      exact hx i (by omega)
    · intro i j hij hj
      rw [Function.update_of_ne (show i ≠ t by omega)]
      by_cases hjt : j = t
      · rw [hjt, Function.update_self]
        exact congrFun (LinearMap.mem_ker.mp hy) (⟨i,by omega⟩ : Fin n)
      rw [Function.update_of_ne hjt]
      exact h0 i j hij (by omega)

/-- A detecting family gives a lower bound on some test determinant. -/
lemma exists_tests (hg : IsGauge v g)
    {r : ℕ} (b : Basis (Fin r) K V) (R : Dual K V → Prop) (c : ℝ)
    (h : ∀ x, ∃ f, R f ∧ g x ≤ exp c * abv v (f x)) :
    ∃ f, (∀ i, R (f i)) ∧ (evalMatrix f b).det ≠ 0 ∧
      logDet v g b ≤ log (abv v (evalMatrix f b).det) + r*c := by
  obtain ⟨x,f,hf,h0⟩ := triang_aux hg b R c h r le_rfl
  have hn (i : Fin r) := (hf i i.isLt).2.1
  have e : (evalMatrix f b).det * b.det x = ∏ i, f i (x i) :=
    (det_evalMatrix_mul b f x).trans <|
      Matrix.det_of_isLowerTriangular _ (fun _ j hij => h0 _ j hij j.isLt)
  have hne := mul_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr (fun i _ => hn i) :
    (evalMatrix f b).det * b.det x ≠ 0)
  refine ⟨f,fun i => (hf i i.isLt).1, hne.1, ?_⟩
  obtain ⟨a,rfl⟩ := exists_basis_det b hne.2
  refine (hg.logDet_le_frameCost b a).trans ?_
  rw [frameCost, sub_le_iff_le_add', ← add_assoc, add_comm (log _),
    ← log_mul ((abv v).pos hne.1).ne' ((abv v).pos hne.2).ne', ← map_mul, e,
    map_prod, log_prod (fun i _ => ((abv v).pos (hn i)).ne')]
  rw [show (r:ℝ)*c = ∑ _i : Fin r, c by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => log_le_of_le_exp_mul (hg.pos (a.ne_zero _)) (hf i i.isLt).2.2

variable {P' K' : Type} [Field K'] [System P' K']
variable {V' : Type} [AddCommGroup V'] [Module K' V'] {w : P'} {g' : V' → ℝ}

/-- Compare along scalar extension, using rational tests detecting the
source gauge on the nose (up to c) and admitting bounded extensions.
No loss related to actual degrees of fields of definition. -/
lemma compare_tests (hg : IsGauge v g)
    {r : ℕ} (b : Basis (Fin r) K V) (b' : Basis (Fin r) K' V')
    (σ : K →+* K') (hσ : ∀ x, abv w (σ x) = abv v x)
    (c c' : ℝ)
    (h : ∀ x, ∃ (f : Dual K V) (f' : Dual K' V'),
      g x ≤ exp c * abv v (f x) ∧ (∀ i, f' (b' i) = σ (f (b i))) ∧
        (∀ y, abv w (f' y) ≤ exp c' * g' y)) :
    logDet v g b ≤ logDet w g' b' + r * (c + c' + arch w (log r)) := by
  obtain ⟨f,hf,hne,hdet⟩ := exists_tests hg b (fun f => ∃ f' : Dual K' V',
      (∀ i, f' (b' i) = σ (f (b i))) ∧ (∀ y, abv w (f' y) ≤ exp c' * g' y))
    c (fun x => by obtain ⟨f,f',h₁,h₂⟩ := h x; exact ⟨f,⟨f',h₂⟩,h₁⟩)
  choose f' hf' hub using hf
  have e : (evalMatrix f' b').det = σ (evalMatrix f b).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => hf' i j)
  have ht := tests_le_logDet (isSeminorm_abv w) f' (fun _ => -c')
    (fun y i => by rw [neg_neg]; exact hub i y) b'
    (by rw [e]; exact (_root_.map_ne_zero _).mpr hne)
  rw [e, hσ, Finset.sum_const, Finset.card_univ, finrank_eq_card_basis b',
    Fintype.card_fin, nsmul_eq_mul] at ht
  linarith

end Determinant

section ShortCost

open Module

local notation "φ" => (algebraMap ℚ qbar)

abbrev pinch (w : Emb qbar) := (w.comap φ).place

lemma pinch_abv (w : Emb qbar) (x : ℚ) :
    (pinch w).abv x = w.abv (φ x) := by simp [pinch]

lemma pinch_mean {f : Place ℚ → ℝ} {m : ℝ} (hf : HasMean f m) :
    HasMean (fun w => f (pinch w)) m :=
  ⟨Emb.light_comp_place φ f hf.light,
    (Emb.mean_comp_place φ f hf.light).trans hf.eq⟩

variable {L : Line ℚ} {A : Cover L}
variable {M : Line qbar} {T : Cover M}

def jetNorm (T : Cover M) (c : qbar) (n : ℕ) (w : Emb qbar) (y : T.W n) :=
  Gauge.sup w (T.jets c (n+1) y)

lemma good_jetNorm (T : Cover M) {c : qbar} (hc : M.d.eval c ≠ 0) (n : ℕ) :
    Good (jetNorm T c n) :=
  good_test (T.frame.Wjets_injective (T.isSplitting hc) (by omega))

variable [SpectralKit]

lemma spectral_emb (T : Cover M) (w : Emb qbar) :
    T.SpectralBounds w.hom (if (pinch w).IsInf then T.deg else (1:ℝ)) := by
  simp [pinch,Place.IsInf]
  rcases w with ⟨(_|p),ι⟩
  · exact SpectralKit.complex ..
  · exact SpectralKit.finite ..

lemma spec_ext_le (e : Change φ A T) (w : Emb qbar) {x : A} (hx : x ∈ A.reg) :
    T.spectral w.hom (e x) ≤ A.spectral (inc (pinch w)) x := by
  refine ((spectral_emb T w).test (e.reg_iff.mpr hx) (spectral_nonneg ..)).mpr ?_
  intro m i
  rw [← _root_.map_pow, e.tracePoly A.frame (A.reg.pow_mem hx _), coeff_map,
    w.norm_hom, ← pinch_abv, ← norm_inc, e.deg]
  exact ((spectral_ref A _).test hx (spectral_nonneg ..)).mp le_rfl m i

lemma local_cost (e : Change φ A T) (w : Emb qbar)
    {r n : ℕ} (b : Basis (Fin r) ℚ (A.W n))
    {D : ℝ} (hD : Detects A n (pinch w) (exp D))
    {c : qbar} {l : ℝ} (hw : T.Window c w l) :
    logDet (pinch w) (g A n (pinch w)) b ≤
      logDet w (jetNorm T c n w) ((e.isBC_W _).basis b) +
        r * (D + (arch w (log (A.deg+1)) + ((n:ℝ)+1)*l) + arch w (log r)) := by
  refine compare_tests ((good_g A.frame n).isGauge _) _ _ φ
    (fun x => (pinch_abv w x).symm) _ _ ?_
  intro x
  obtain ⟨z,hz,hz',i,hi⟩ := hD x
  let f' : Dual _ (T.W n) := lcoeff qbar i ∘ₗ T.tracePoly ∘ₗ
    LinearMap.mulLeft _ (e z) ∘ₗ (T.W n).subtype
  refine ⟨_,f',hi,fun j => ?_, fun y => ?_⟩
  · rw [IsBC.basis_apply]
    change (T.tracePoly (e z * e (b j))).coeff i = _
    rw [← _root_.map_mul, e.tracePoly A.frame (A.reg.mul_mem hz (b j).prop.1),
      coeff_map, test_def]
  · rw [abv_emb, ← Emb.norm_hom, exp_add, mul_assoc]
    have hez := e.reg_iff.mpr hz
    refine ((spectral_emb T w).trace (T.reg.mul_mem hez y.prop.1) i).trans ?_
    refine mul_le_mul ?_ ?_ (spectral_nonneg ..) (exp_pos _).le
    · simp [pinch, Place.IsInf, arch, e.deg]
      split
      · rw [exp_log (by positivity)]
        simp
      · simp
    · exact (spectral_mul_le _ hez y.prop.1).trans <|
        (mul_le_of_le_one_left (spectral_nonneg ..)
          ((spec_ext_le e w hz).trans hz')).trans <|
            hw.bound y.prop (sup_nonneg ..) (fun i => Gauge.le_sup w (T.jets c (n+1) y) i)

variable {B : Base} {bad : Set ℕ}

lemma global_cost {A : Cover B.line} (e : Change φ A T)
    (hb : bad.Finite) (hg : GoodOutside bad A)
    {c : qbar} (hc : M.d.eval c ≠ 0) {l : Emb qbar → ℝ}
    (hl : Light l) (hw : ∀ w, T.Window c w (l w)) (n : ℕ) :
    let r := finrank ℚ (A.W n)
    cost (g A n) ≤ jetCost T c n (n+1) +
      r * (shape A.deg * mean (allow bad n) +
        (log (A.deg+1) + ((n:ℝ)+1) * mean l) + log r) := by
  have := A.finite_W n
  let b := finBasis ℚ (A.W n)
  exact (pinch_mean ((good_g A.frame n).hasMean_logDet b)).le
    (((good_jetNorm T hc n).hasMean_logDet ((e.isBC_W _).basis b)).add
      ((((pinch_mean (allow_light hb n).hasMean).const_mul (shape A.deg)).add
        ((hasMean_arch _).add (hl.hasMean.const_mul _)) |>.add (hasMean_arch _)).const_mul _))
    (fun w => local_cost e w b (detects_allow A.frame hg _ _) (hw w))

def twist (L : Line ℚ) := L.d.natDegree + 1

/-- log-rank contribution per degree when normalized by shape. -/
def dimFee (n : ℕ) : ℝ := log ((n:ℝ)+1+1)+1

omit [SpectralKit] in
lemma dimFee_nn (n : ℕ) : 0 ≤ dimFee n :=
  add_nonneg (log_nonneg (by linarith)) zero_le_one

omit [SpectralKit] in
lemma dimension (A : Cover L) (n : ℕ) :
    (finrank ℚ (A.W n):ℝ) ≤ ((n:ℝ)+1)*A.deg := by
  exact_mod_cast (show finrank ℚ (A.W n) ≤ (n+1)*A.deg from
    by simpa using A.finrank_W_le n)

omit [SpectralKit] in
lemma dimFee_bound (A : Cover L) (n : ℕ) :
    log (finrank ℚ (A.W n) + 1) ≤ dimFee n * shape A.deg :=
  (log_le_log (by positivity) (add_le_add_left (dimension A n) _)).trans
    (prod_le_shape (by positivity) _)

omit [SpectralKit] in
lemma log_nat_step (r : ℕ) : log r ≤ log (r+1) := by
  rcases r.eq_zero_or_pos with rfl|hr
  · simp
  · exact log_le_log (by positivity) (by linarith)

theorem short_cost [WindowKit] [DetCost] (B : Base) (hb : bad.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Cover B.line, A.Regular → GoodOutside bad A →
      cost (g A (twist B.line)) ≤ C * A.deg * shape A.deg := by
  let M := B.line.map φ
  let n := twist B.line
  have hn : n = M.d.natDegree + 1 := by simp [n,twist,M,Line.map]
  obtain ⟨c,hc⟩ : ∃ c, M.d.eval c ≠ 0 := by
    by_contra! h
    exact M.ne (Polynomial.funext (fun x => by simpa using h x))
  obtain ⟨D,hD,hd⟩ := DetCost.spec M c hc
  obtain ⟨K,hK,hk⟩ := WindowKit.bound M c hc
  let U := mean (allow bad n)
  have hu : 0 ≤ U := mean_nonneg (allow_light hb n) (allow_nonneg _ _)
  have hnfee := dimFee_nn n
  let C := D + (n+1:ℝ) * (U + (1 + ((n:ℝ)+1)*K) + dimFee n)
  refine ⟨C, by unfold C; positivity, fun A hr hg => ?_⟩
  let T := A.map φ
  let e : Change φ A T := A.change φ
  have ht := hr.change e
  have hj := hd T T ht.1 ht n hn.ge (by omega) (n+1) le_rfl (by omega)
  rw [e.deg] at hj
  have hs := shape_nonneg A.deg
  obtain ⟨l,hl,_,hw⟩ := hk T.deg
  have hw' := hw (ht.1.budget ht)
  have hm : mean l ≤ K * shape A.deg := by
    refine hl.cost.trans ?_
    rw [e.deg]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_shape A.deg)) (zero_le_one.trans hK)
    exact log_le_log (by positivity) (by linarith)
  refine (global_cost e hb hg hc hl.light hw' n).trans ?_
  let s := shape A.deg
  calc
    _ ≤ D * A.deg * s + ((n:ℝ)+1)*A.deg *
        (s*U + (s + ((n:ℝ)+1) * (K*s)) + dimFee n * s) := by
      apply add_le_add (hj.trans (mul_le_mul_of_nonneg_left (le_shape _) (by positivity)))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity) |>.trans <|
        mul_le_mul_of_nonneg_right (dimension A n) (by unfold s; positivity)
      exact add_le_add (add_le_add le_rfl (add_le_add (plus_le_shape _)
        (mul_le_mul_of_nonneg_left hm (by positivity))))
        ((log_nat_step _).trans (dimFee_bound ..))
    _ = _ := by unfold C s; ring

end ShortCost
end OAI.NumberTheory.Transcendence.Curves.RCost.BoundsArithmetic
