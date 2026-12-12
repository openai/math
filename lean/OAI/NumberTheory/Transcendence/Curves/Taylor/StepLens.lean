module

public import OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import Mathlib.Analysis.Analytic.Constructions
import OAI.NumberTheory.Transcendence.Curves.RCost.Wjets
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Moderate stabilized frame

Over each ordinary point of a complex line minus punctures,
evaluation on all the sheets, augmented with a complementary
projection, identifies a fixed space of sections with the fiber
plus a fixed direct summand. Both directions are uniformly bounded
polynomially in the number of sheets and the core radius.

The projection, depending polynomially on the base point z,
is constructed by polynomial extraction: multiply the section
by the difference quotient of a pure power polynomial,
then take the high part. In taking the high part we kill the low
part via interpolation on selected low jets.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Step

open Real MatrixApprox
open scoped Classical

@[expose] public section

variable {L : Line ℂ}

structure Lens (A : Cover L) where
  n : ℕ
  m : ℕ
  sectionAt : Fin n → A
  auxiliary : Fin m → Fin n → ℂ → ℂ
  chart (z : ℂ) (hz : L.d.eval z ≠ 0) :
    Coord (Fin n) (A.Fiber (.id ℂ) z ⊕ Fin m) ℂ

structure Lens.Sound {A : Cover L} (f : Lens A) (C : ℝ) : Prop where
  small_n : f.n ≤ A.deg * (L.d.natDegree + 2)
  mem (i) : f.sectionAt i ∈ A.W (L.d.natDegree + 1)
  analytic (j i z) : AnalyticAt ℂ (f.auxiliary j i) z
  sheet (z hz p i) :
    (f.chart z hz).inv (.inl p) i = p.val (f.sectionAt i)
  aux (z hz j i) :
    (f.chart z hz).inv (.inr j) i = f.auxiliary j i z
  small (z hz) (R : ℝ) (hR : 0 ≤ R) (hb : ‖z‖ ≤ exp R)
      (hd : ∀ w, ‖w - z‖ < (exp R)⁻¹ → L.d.eval w ≠ 0) :
    (f.chart z hz).Small (C * (log (A.deg + 2) + R))
end

namespace Lens

open Module Arith

variable {L : Line ℂ} {A : Cover L}

abbrev dim (A : Cover L) (k : ℕ) := finrank ℂ (A.W k)
abbrev I (A : Cover L) (k : ℕ) := Fin (dim A k)

structure Pivot (A : Cover L) (c : ℂ) (k : ℕ) where
  b : Basis (I A k) ℂ (A.W k)
  slot : I A k → A.Fiber (.id ℂ) c × Fin (k+1)
  coord (x : A.W k) (i) : b.repr x i = A.jets c (k+1) x (slot i)
  small (i j) : ‖A.jets c (k+1) (b i) j‖ ≤ 1

variable {c : ℂ}

attribute [local instance] Cover.finite_W

theorem exists_pivot (A : Cover L) (hc : L.d.eval c ≠ 0) (k : ℕ) :
    Nonempty (Pivot A c k) := by
  obtain ⟨b,h,hb⟩ := Gauge.exists_pivot_small (IsAbsoluteValue.toAbsoluteValue norm)
    (finBasis ℂ (A.W k))
    (A.frame.Wjets_injective (l := k+1) (A.isSplitting hc) (by omega))
  choose s hs using h
  exact ⟨b, s, fun x i => (hs i x).symm, hb⟩

namespace Pivot
variable {k : ℕ} (p : Pivot A c k)

abbrev t (A : Cover L) (c : ℂ) := A.t - algebraMap ℂ A c

def low (i : I A k) : A →ₗ[ℂ] ℂ := LinearMap.proj (p.slot i) ∘ₗ A.jets c (k+1)

def high (i : I A k) : A →ₗ[ℂ] ℂ :=
  LinearMap.proj ((p.slot i).1, ⟨k+1+(p.slot i).2.val, by omega⟩) ∘ₗ
    A.jets c (2*(k+1))

/-- High-part extractor: kill low part by interpolation. -/
def grab (i : I A k) : A →ₗ[ℂ] ℂ :=
  p.high i - ∑ j, p.high i (p.b j) • p.low j

theorem grab_apply (i) (u : A) :
    p.grab i u = p.high i u - ∑ j, p.low j u * p.high i (p.b j) := by
  simp [grab, LinearMap.sum_apply, mul_comm]

theorem grab_zero (i) (u : A.W k) : p.grab i u = 0 := by
  rw [grab_apply, sub_eq_zero]
  conv_lhs => rw [← p.b.sum_repr u]
  simp [p.coord, low]

theorem grab_shift (i) (u : A) :
    p.grab i (t A c ^ (k+1) * u) = p.low i u := by
  rw [grab_apply]
  simp [low, high, t, jets_shift, fun j => not_le.mpr (p.slot j).2.isLt]
  rfl

def psi (z : ℂ) (i : I A k) : A →ₗ[ℂ] ℂ :=
  p.grab i ∘ₗ LinearMap.mulLeft ℂ (∑ j ∈ Finset.range (k+1),
    t A c ^ j * algebraMap ℂ A (z-c) ^ (k+1-1-j))

theorem psi_shift (z : ℂ) (i) (u : A.W k) :
    p.psi z i (t A z * (u : A)) = p.b.repr u i := by
  rw [psi, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ← mul_assoc, show t A z = t A c - algebraMap ℂ A (z-c) by unfold t; rw [map_sub]; ring,
    geom_sum₂_mul, sub_mul, ← map_pow, ← Algebra.smul_def, map_sub, map_smul,
    grab_shift, grab_zero, smul_zero, sub_zero, p.coord]
  rfl

theorem psi_apply (z : ℂ) (i) (a : A) :
    p.psi z i a = ∑ j ∈ Finset.range (k+1),
      (z-c)^(k-j) * p.grab i (t A c^j * a) := by
  rw [psi, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (t A c ^ j), mul_assoc, ← map_pow, ← Algebra.smul_def, map_smul]
  rfl

theorem analytic_psi (i) (a : A) (z : ℂ) : AnalyticAt ℂ (fun w => p.psi w i a) z := by
  simp_rw [psi_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => ((analyticAt_id.sub analyticAt_const).pow _).mul analyticAt_const

abbrev Slot (A : Cover L) (k : ℕ) (z : ℂ) := A.Fiber (.id ℂ) z ⊕ I A k

def rd (z : ℂ) : A.W ((k+1 : ℕ) : ℤ) →ₗ[ℂ] (Slot A k z → ℂ) where
  toFun a := Sum.elim (fun i => i.val a) (fun j => p.psi z j a)
  map_add' a b := by
    refine funext ?_
    rintro (i|i)
    · exact map_add i.val _ _
    · exact map_add (p.psi z i) _ _
  map_smul' t a := by
    refine funext ?_
    rintro (i|i)
    · exact Sol.map_smul i.val _ _
    · exact map_smul (p.psi z i) _ _

/-- Two sections with the same eval differ by a linear factor times
a section whose coordinates can be read off via the complementary projections. -/
theorem diff {z : ℂ} (hz : L.d.eval z ≠ 0)
    (a b : A.W ((k+1 : ℕ) : ℤ))
    (h : ∀ i : A.Fiber (.id ℂ) z, i.val a = i.val b) :
    ∃ u : A.W k, (a : A) = b + t A z * u ∧
      ∀ i, p.b.repr u i = p.psi z i a - p.psi z i b := by
  obtain ⟨u,hu,he⟩ := (A.frame.jets_zero_iff (A.isSplitting hz) (l := 1)
    (sub_mem a.property b.property)).mp (by
      funext ⟨i, j⟩
      rw [Subsingleton.elim j 0]
      simp [jets_apply, h])
  rw [pow_one] at he
  let w : A.W k := ⟨u, by simpa using hu⟩
  exact ⟨w, (sub_eq_iff_eq_add'.mp he), fun i => by
    rw [← map_sub, he]
    exact (p.psi_shift z i w).symm⟩

theorem rd_injective {z : ℂ} (hz : L.d.eval z ≠ 0) :
    Function.Injective (p.rd z) := by
  intro a b h
  obtain ⟨u,e,hu⟩ := p.diff hz a b (fun i => congrFun h (.inl i))
  have : u = 0 := p.b.repr.injective <| by
    ext i
    rw [hu, map_zero, Finsupp.zero_apply]
    exact sub_eq_zero.mpr (congrFun h (.inr i))
  rw [this, Submodule.coe_zero, mul_zero, add_zero] at e
  exact Subtype.ext e

theorem rd_bijective (hk : L.d.natDegree ≤ k) {z : ℂ} (hz : L.d.eval z ≠ 0) :
    Function.Bijective (p.rd z) := by
  have h := p.rd_injective hz
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [finrank_fintype_fun_eq_card, Fintype.card_sum, (A.isSplitting hz).card, Fintype.card_fin]
  rw [← A.frame.finrank_add_deg (l := 1) (fun i => by have := A.frame.wt_le i; omega)]
  rw [show ((k+1 : ℕ) : ℤ) - (1:ℕ) = k by omega, mul_one, add_comm]

def eqv (hk : L.d.natDegree ≤ k) {z : ℂ} (hz : L.d.eval z ≠ 0) :=
  LinearEquiv.ofBijective (p.rd z) (p.rd_bijective hk hz)

section
variable {ι κ V W : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

def chartOf (b : Basis ι ℂ V) (b' : Basis κ ℂ W) (e : V ≃ₗ[ℂ] W) : Coord ι κ ℂ where
  mat := LinearMap.toMatrix b' b e.symm.toLinearMap
  inv := LinearMap.toMatrix b b' e.toLinearMap
  mat_inv := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
    intro
    congr; exact Subsingleton.elim ..
  inv_mat := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
    intro
    congr; exact Subsingleton.elim ..

end

variable (q : Pivot A c (k+1)) (hk : L.d.natDegree ≤ k)

def lens (hk : L.d.natDegree ≤ k) : Lens A where
  n := dim A (k+1)
  m := dim A k
  sectionAt i := q.b i
  auxiliary j i z := p.psi z j (q.b i)
  chart _ hz := chartOf q.b (Pi.basisFun ..) (p.eqv hk hz)

theorem inv (z hz) (j : Slot A k z) (i : I A (k+1)) :
    ((p.lens q hk).chart z hz).inv j i = p.rd z (q.b i) j := by
  simp only [lens, chartOf, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  rfl

theorem mat (z hz) (i : I A (k+1)) (j : Slot A k z) :
    ((p.lens q hk).chart z hz).mat i j =
      q.b.repr ((p.eqv hk hz).symm (Pi.single j 1)) i := by
  simp only [lens, chartOf, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  rfl

end Pivot

open Pivot

variable {z : ℂ} {k : ℕ} {B : ℝ}

structure Control (A : Cover L) (c z : ℂ) (k : ℕ) (B : ℝ) : Prop where
  two : (2:ℝ) ≤ B
  base : 2 * ((k : ℝ)+2) ≤ B
  size : (dim A k : ℝ) ≤ B
  disk : ∀ w, ‖w - c‖ < 4 → L.d.eval w ≠ 0
  far : (1 + ‖z-c‖)^(k+1) ≤ B
  lift : ∀ y : A.Fiber (.id ℂ) z → ℂ, (∀ i, ‖y i‖ ≤ 1) →
    ∃ a : A.W ((k+1 : ℕ) : ℤ), (∀ i : A.Fiber (.id ℂ) z, i.val a = y i) ∧
      ∀ p : A.Pt (.id ℂ), ‖A.z p - c‖ < 1 → ‖p a‖ ≤ B

namespace Control

variable (h : Control A c z k B)
include h

theorem one : 1 ≤ B := one_le_two.trans h.two

theorem nn : 0 ≤ B := zero_le_one.trans h.one

theorem add_bound {s t : ℝ} {n : ℕ} (hs : s ≤ B ^ n) (ht : t ≤ B ^ n) :
    s + t ≤ B ^ (n+1) := by
  rw [pow_succ']
  refine (add_le_add hs ht).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right h.two (pow_nonneg h.nn _)

theorem sum_bound {ι : Type} (s : Finset ι) (f : ι → ℂ) (hs : (s.card : ℝ) ≤ B)
    {n : ℕ} (hf : ∀ i ∈ s, ‖f i‖ ≤ B ^ n) : ‖∑ i ∈ s, f i‖ ≤ B ^ (n+1) := by
  rw [pow_succ']
  refine (norm_sum_le_of_le s hf).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (pow_nonneg h.nn _)

theorem bpow (n : ℕ) (hn : 1 ≤ n := by decide) : B ≤ B ^ n :=
  le_self_pow₀ h.one (by omega)

omit h in
def Mild (c : ℂ) (a : A) (M : ℝ) : Prop :=
  ∀ p : A.Pt (.id ℂ), ‖A.z p - c‖ < 1 → ‖p a‖ ≤ M

omit h in
theorem Mild.shift {a : A} {M : ℝ} (ha : Mild c a M) (j : ℕ) :
    Mild c (Pivot.t A c^j * a) M := by
  intro p hp
  rw [map_mul, map_pow, norm_mul, norm_pow, Pivot.t, map_sub, ← Cover.z, p.commutes]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp.le)).trans (ha p hp)

variable [SpectralKit]

theorem jets {a : A} {M : ℝ} (hm : 0 ≤ M) (ha : Mild c a M) (n : ℕ) (j) :
    ‖A.jets c n a j‖ ≤ M := by
  have d := SpectralKit.diskComplex A (.id ℂ) zero_lt_one (c := c)
    (fun w hw => by simpa using h.disk w (hw.trans (by norm_num)))
  simpa [jets_apply] using d.cauchy hm ha j.1 j.2.val

theorem spectral_basis {l : ℕ} (hl : l ≤ k+1) (p : Pivot A c l) (i) :
    A.spectralAt (.id ℂ) c 1 (p.b i) ≤ B := by
  have d := SpectralKit.diskComplex A (.id ℂ) (by norm_num : (0:ℝ) < 4) (c := c)
    (fun w hw => by simpa using h.disk w hw)
  norm_num at d
  refine (d.window (p.b i).property zero_le_one (fun j n hn => ?_)).trans ?_
  · rw [one_pow, mul_one]
    exact p.small i (j, ⟨n, by omega⟩)
  · rw [mul_one]
    apply le_trans _ h.base
    have : (l:ℝ) ≤ k + 1 := by exact_mod_cast hl
    linarith only [this]

theorem basis {l : ℕ} (hl : l ≤ k+1) (p : Pivot A c l) (i) :
    Mild c (p.b i : A) B :=
  fun _ hp => (le_spectralAt (p.b i).property.1 _ hp.le).trans (h.spectral_basis hl p i)

theorem sheet (q : Pivot A c (k+1)) (i) (j : A.Fiber (.id ℂ) z) :
    ‖j.val (q.b i)‖ ≤ B^2 := by
  refine ((SpectralKit.complex A (.id ℂ)).growthAt (q.b i).property c zero_lt_one j.val).trans ?_
  rw [j.property, div_one, pow_two]
  exact mul_le_mul (h.spectral_basis le_rfl q i) ((pow_le_pow_left₀ (by positivity)
    (max_le (by simp) (by simp)) _).trans h.far) (by positivity) h.nn

variable (p : Pivot A c k) (q : Pivot A c (k+1))

theorem grab {a : A} (ha : Mild c a B) (i) : ‖p.grab i a‖ ≤ B^4 := by
  rw [grab_apply]
  refine (norm_sub_le ..).trans (h.add_bound (n := 3)
    ((h.jets h.nn ha _ _).trans (h.bpow 3)) ?_)
  refine h.sum_bound _ _ (by simpa using h.size) (n := 2) (fun j _ => ?_)
  rw [norm_mul, pow_two]
  exact mul_le_mul (h.jets h.nn ha _ _) (h.jets h.nn (h.basis (Nat.le_succ _) p j) _ _)
    (norm_nonneg _) h.nn

theorem psi {a : A} (ha : Mild c a B) (i) : ‖p.psi z i a‖ ≤ B^6 := by
  rw [psi_apply]
  refine h.sum_bound _ _ ?_ (n := 5) (fun j _ => ?_)
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith only [h.base, Nat.cast_nonneg (α := ℝ) k]
  · rw [norm_mul, norm_pow, pow_succ' B 4]
    refine mul_le_mul (le_trans ?_ h.far) (h.grab p (ha.shift j) i) (norm_nonneg _) h.nn
    exact (pow_le_pow_left₀ (norm_nonneg _) (by simp : ‖z-c‖ ≤ 1+‖z-c‖) _).trans
      (pow_le_pow_right₀ (by simp) (by omega))

theorem of_unit (hz : L.d.eval z ≠ 0) (a : A.W ((k+1:ℕ) : ℤ))
    (ha : ∀ j, ‖p.rd z a j‖ ≤ 1) : Mild c (a : A) (B^11) := by
  obtain ⟨b,hb,hb'⟩ := h.lift (fun i => i.val a) (fun i => ha (.inl i))
  obtain ⟨u,e,hu⟩ := p.diff hz a b (fun i => (hb i).symm)
  have he (i) : ‖p.b.repr u i‖ ≤ B^7 := by
    rw [hu]
    exact (norm_sub_le ..).trans <| h.add_bound ((ha (.inr i)).trans
      (one_le_pow₀ h.one)) (h.psi p hb' i)
  intro j hj
  have hj' : ‖j u‖ ≤ B^9 := by
    rw [← p.b.sum_repr u, Submodule.coe_sum, map_sum]
    refine h.sum_bound _ _ (by simpa using h.size) (n := 8) (fun i _ => ?_)
    rw [SetLike.val_smul, Sol.map_smul, norm_mul, RingHom.id_apply, pow_succ B 7]
    exact mul_le_mul (he i) (h.basis (Nat.le_succ _) p i j hj)
      (norm_nonneg _) (pow_nonneg h.nn _)
  rw [e, map_add, map_mul]
  refine (norm_add_le ..).trans <| h.add_bound ((hb' j hj).trans (h.bpow 10)) ?_
  rw [norm_mul, pow_succ', Pivot.t, map_sub, j.commutes, RingHom.id_apply, ← Cover.z]
  refine mul_le_mul (le_trans ?_ h.far) hj' (norm_nonneg _) h.nn
  apply le_trans _ (le_self_pow₀ (by simp) (by omega))
  rw [norm_sub_rev z]
  exact (norm_sub_le_norm_sub_add_norm_sub _ c _).trans (by gcongr)

set_option backward.isDefEq.respectTransparency.types false in
theorem small (hk : L.d.natDegree ≤ k) (hz : L.d.eval z ≠ 0)
    {r : ℝ} (hr : B^11 ≤ exp r) :
    ((p.lens q hk).chart z hz).Small r := by
  constructor
  · intro i j
    change Slot A k z at j
    rw [p.mat, q.coord]
    refine (h.jets (pow_nonneg h.nn 11) (h.of_unit p hz _ ?_) _ _).trans hr
    intro t
    rw [show p.rd z _ = Pi.single j 1 from (p.eqv hk hz).apply_symm_apply _]
    rw [Pi.single_apply]
    split <;> simp
  · intro j i
    rw [p.inv]
    apply le_trans _ hr
    rcases j with j|j
    · exact (h.sheet q i j).trans (pow_le_pow_right₀ h.one (by decide))
    · exact (h.psi p (h.basis le_rfl q i) j).trans (pow_le_pow_right₀ h.one (by decide))

end Control

theorem dim_bound (A : Cover L) (k : ℕ) : dim A k ≤ A.deg * (k+1) := by
  simpa using A.frame.finrank_W_le k

theorem control [SpectralKit] [LiftKit]
    (hc : ∀ w, ‖w-c‖ < 4 → L.d.eval w ≠ 0)
    {S : ℝ} (hs : 64 * (L.d.natDegree + 2 : ℝ) ≤ S) (hs' : 2 + ‖c‖ ≤ S)
    (A : Cover L) {R : ℝ} (hr : 0 ≤ R) (hz : ‖z‖ ≤ exp R)
    (hd : ∀ w, ‖w-z‖ < (exp R)⁻¹ → L.d.eval w ≠ 0) :
    Control A c z L.d.natDegree
      ((S * (A.deg + 2) * exp R) ^ (64 * (L.d.natDegree + 3)^2 + (L.d.natDegree + 1))) := by
  let T := S * (A.deg + 2) * exp R
  have e := one_le_exp hr
  have n : 1 ≤ (A.deg + 2 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) A.deg]
  have s : 2 ≤ S := (le_add_of_nonneg_right (norm_nonneg _)).trans hs'
  have a : S * (A.deg + 2) ≤ T := le_mul_of_one_le_right (by positivity) e
  have b := (le_mul_of_one_le_right (by positivity) n).trans a
  have ht : 1 ≤ T := one_le_two.trans (s.trans b)
  have hb := le_self_pow₀ ht (show 64 * (L.d.natDegree + 3)^2 + (L.d.natDegree + 1) ≠ 0 by omega)
  refine ⟨s.trans (b.trans hb), (le_trans ?_ hs).trans (b.trans hb), ?_, hc, ?_, ?_⟩
  · gcongr; norm_num
  · apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (dim_bound ..))
    push_cast
    apply le_trans _ (a.trans hb)
    rw [mul_comm]
    gcongr
    · linarith only [hs, Nat.cast_nonneg (α := ℝ) L.d.natDegree]
    · simp
  · refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
      (pow_le_pow_right₀ ht (Nat.le_add_left ..))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) n) (exp_nonneg R))
    nlinarith only [hs', hz, norm_sub_le z c, e, norm_nonneg c]
  intro y hy
  obtain ⟨x,hx,j,f⟩ := LiftKit.complex A e hz hd y hy
  have hw : x ∈ A.W ((L.d.natDegree+1 : ℕ) : ℤ) := by simpa
  refine ⟨⟨x,hw⟩, j, fun p hp => ((SpectralKit.complex ..).growth hw p).trans ?_⟩
  conv_rhs => rw [pow_add]
  refine mul_le_mul (f.trans ?_) (pow_le_pow_left₀ (by positivity) (max_le ht
    (le_trans ?_ (hs'.trans b))) _) (by positivity) (by positivity)
  · gcongr
    linarith only
  · exact (norm_le_norm_sub_add _ _).trans (by gcongr; exact hp.le.trans one_le_two)

lemma choose_center (L : Line ℂ) :
    ∃ c : ℂ, ∀ w, ‖w-c‖ < 4 → L.d.eval w ≠ 0 := by
  obtain ⟨b,hb⟩ := ((L.d.roots.toFinset.finite_toSet).image norm).bddAbove
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm ℂ (4+b)
  refine ⟨c, fun w hw hz => ?_⟩
  have hw' : ‖w‖ ≤ b := hb ⟨w, by simpa [Polynomial.mem_roots L.ne], rfl⟩
  rw [norm_sub_rev] at hw
  exact hc.not_ge ((norm_le_norm_sub_add c w).trans (add_le_add hw.le hw'))

lemma cst {S : ℝ} (hs : 1 ≤ S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (R : ℝ), 0 ≤ R →
      ((S * (d+2) * exp R)^n)^11 ≤ exp (C * (log (d+2) + R)) := by
  have h₁ : 0 < log 2 := log_pos (by norm_num)
  have := log_nonneg hs
  refine ⟨11*(n*(log S / log 2 + 1)), by positivity, fun d R hr => ?_⟩
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp]
  push_cast
  rw [mul_assoc, mul_assoc]
  gcongr
  rw [add_mul, one_mul, add_assoc]
  gcongr
  exact (div_mul_cancel₀ _ h₁.ne').symm.le.trans (by
    gcongr
    exact le_add_of_le_of_nonneg (by gcongr; simp) hr)

public theorem supply [SpectralKit] [LiftKit] (L : Line ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Cover L, ∃ f : Lens A, f.Sound C := by
  obtain ⟨c,hc⟩ := choose_center L
  have hc' := hc c (by norm_num)
  let S := max (64 * (L.d.natDegree + 2 : ℝ)) (2 + ‖c‖)
  have hs : 1 ≤ S := le_trans (by linarith only [norm_nonneg c]) (le_max_right _ _)
  obtain ⟨C,hC,h⟩ := cst hs (64 * (L.d.natDegree + 3)^2 + (L.d.natDegree + 1))
  refine ⟨C,hC, fun A => ?_⟩
  obtain ⟨p⟩ := exists_pivot A hc' L.d.natDegree
  obtain ⟨q⟩ := exists_pivot A hc' (L.d.natDegree+1)
  refine ⟨p.lens q le_rfl, ?_, fun i => ?_, fun j i z => p.analytic_psi j (q.b i) z,
    fun z hz j i => p.inv q le_rfl z hz (.inl j) i,
    fun z hz j i => p.inv q le_rfl z hz (.inr j) i, fun z hz R hr hb hd => ?_⟩
  · exact dim_bound A (L.d.natDegree+1)
  · rw [← Nat.cast_one, ← Nat.cast_add]
    exact (q.b i).property
  · exact (control hc (le_max_left ..) (le_max_right ..) A hr hb hd).small p q le_rfl hz
      (h A.deg R hr)

end Lens
end OAI.NumberTheory.Transcendence.Curves.Cover.Step
