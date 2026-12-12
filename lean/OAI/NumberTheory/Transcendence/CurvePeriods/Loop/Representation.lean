module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Parameters
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.PowerSeries

/-!
# The polynomial representation used for the loop gate

The clock representation for a family of matrices, one per sample. We
need two universal integral polynomial matrices:

1. for one matrix per sample; for endpoint frame bounds;
2. for one primitive matrix repeated and embedded; to test the arc property.

The log-norm and degree bounds work uniformly for the two.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm


variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable (k : Clock I C Y)

def rep (A : I → Matrix Y Y R) : Matrix k.Idx k.Idx R :=
  k.yLift fun i => (A i)ᵀ

lemma rep_mul (A B : I → Matrix Y Y R) :
    rep k (A * B) = rep k A * rep k B := by
  simp only [rep, Pi.mul_apply, transpose_mul, Clock.yLift_mul]

lemma rep_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    rep (R := R) k 1 = 1 := by
  simp only [rep, Pi.one_apply, transpose_one, Clock.yLift_one]

lemma rep_map (A : I → Matrix Y Y R) (f : R →+* S) :
    (rep k A).map f = rep k (fun i => (A i).map f) :=
  k.yLift_map _ f

variable {d : ℕ} {k}

/-- Our universal inputs use just entries of degree one and norm one
or smaller. -/
lemma rep_poly_small (h : SmallClock k d) {V : Type} {A : I → Matrix Y Y (MvPolynomial V ℤ)}
    (hA : ∀ i x y, (A i x y).totalDegree ≤ 1 ∧ ‖A i x y‖ ≤ 1) (u v) :
    (rep k A u v).totalDegree ≤ d ∧ ‖rep k A u v‖ ≤ exp d := by
  classical
  constructor
  · refine le_trans (k.degree_aff_le (D := 1) ?_ (by simp) u v) (by simpa using h.order)
    intro x y
    rw [Clock.yMat_eq, blockDiagonal_apply]
    split
    · rcases x with ⟨c|x, i⟩ <;> rcases y with ⟨c'|y, j⟩
      · rw [fromBlocks_apply₁₁, one_apply]
        split <;> simp
      · simp
      · simp
      · exact (hA i y x).1
    · simp
  · refine (entry_le_opNorm _ u v).trans ((k.norm_yLift_le (le_max_left ..) ?_).trans h.norm)
    intro i
    refine le_max_of_le_right ?_
    simpa using opNorm_le_card (A := (A i)ᵀ) zero_le_one (fun x y => (hA i y x).2)

section Universal
open MvPolynomial

def varMatrices (I Y : Type) (i : I) : Matrix Y Y (MvPolynomial (I × Y × Y) ℤ) :=
  of fun x y => X (i,x,y)

variable {R : Type} [CommRing R]

lemma rep_eval [Algebra ℤ R] (A : I → Matrix Y Y R) (u v : k.Idx) :
    rep k A u v =
      aeval (fun p : I × Y × Y => A p.1 p.2.1 p.2.2) (rep k (varMatrices I Y) u v) := by
  let f : MvPolynomial (I × Y × Y) ℤ →+* R := (aeval (fun p : I × Y × Y => A p.1 p.2.1 p.2.2)).toRingHom
  have hv : (fun i => (varMatrices I Y i).map f) = A := by
    ext i x y
    simp [varMatrices, f]
  exact (congrArg (fun M => M u v) ((rep_map k _ f).trans (congrArg (rep k) hv))).symm

lemma rep_series_bound (h : SmallClock k d) {K : Type} [Field K] (σ : K →+* ℂ)
    (A : I → Matrix Y Y (PowerSeries K)) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i x y n, ‖σ (PowerSeries.coeff n (A i x y))‖ ≤ exp (a + a * n)) (u v) (n : ℕ) :
    ‖σ (PowerSeries.coeff n (rep k A u v))‖ ≤ exp (d + (d:ℝ) + n + (d * a + a * n)) := by
  obtain ⟨hd, hn⟩ := rep_poly_small h (A := varMatrices I Y) (by simp [varMatrices]) u v
  rw [rep_eval A]
  exact norm_map_coeff_aeval_le σ ha (x := fun p : I × Y × Y => A p.1 p.2.1 p.2.2)
    (fun p n _ => hA _ _ _ n) hd hn

end Universal

open Topology MvPolynomial in
lemma rep_tendsto {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {α : Type*} {l : Filter α} {A : α → I → Matrix Y Y T} {B : I → Matrix Y Y T}
    (h : ∀ i x y, Tendsto (fun a => A a i x y) l (𝓝 (B i x y))) (u v : k.Idx) :
    Tendsto (fun a => rep k (A a) u v) l (𝓝 (rep k B u v)) := by
  conv => enter [1, a]; rw [rep_eval]
  rw [rep_eval B]
  induction rep k (varMatrices I Y) u v using MvPolynomial.induction_on with
  | C => simp [tendsto_const_nhds]
  | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | mul_X _ p hx => simpa only [map_mul, aeval_X] using hx.mul (h p.1 p.2.1 p.2.2)

section ArcTest
open Groups MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
variable (k) {a : ι → ℕ} {b : Y → ℕ} (r : Repeat a b)

/-- Primitive repeated test. -/
def repTest : Arc.Poly ι k.Idx :=
  rep k fun _ => r.lift (of fun x y => X (false,x,y))

lemma run_repTest {T : Type} [CommRing T] (g : GL ι T) :
    run (repTest k r) g = rep k fun _ => r.lift g.val := by
  let f := (aeval (glEntries g) (R := ℤ)).toRingHom
  change (rep k fun _ => r.lift _).map f = _
  rw [rep_map, ← r.lift_map]
  have : (of fun x y => X (false,x,y)).map f = g.val := by ext; simp [f, glEntries]
  rw [this]

variable {k}

lemma test_repTest [DecidableEq I] [DecidableEq C] (h : SmallClock k d) :
    Test a d (repTest k r) := by
  let z : Arc.Poly ι ι := of fun x y => X (false,x,y)
  have hs := rep_poly_small h (A := fun _ => r.lift z) (by
    intro _ i j
    rcases r.entry i j with he|⟨x,y,he⟩
    · rw [he, one_apply]
      split <;> simp
    · simp [he, z])
  refine ⟨fun u v => (hs u v).1, fun u v => (hs u v).2, h.card, ?_, ?_⟩
  · rw [run_repTest, Units.val_one, r.lift_one]
    exact rep_one k
  · intro g h _ _
    rw [run_repTest, run_repTest, run_repTest, Units.val_mul, r.lift_mul]
    exact rep_mul ..

end ArcTest

section Frames

def frame (k : Clock I C Y) (m : ℕ) (A : I → Matrix Y Y (PowerSeries R)) :
    Matrix (k.Idx × Fin m) (k.Idx × Fin m) R :=
  jetMat m (rep k A)

variable (k) (m : ℕ)

lemma frame_mul (A B : I → Matrix Y Y (PowerSeries R)) :
    frame k m (A * B) = frame k m A * frame k m B := by
  rw [frame, rep_mul, jetMat_mul]; rfl

lemma frame_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    frame (R := R) k m 1 = 1 := by
  rw [frame, rep_one, jetMat_one]

open PowerSeries in
lemma frame_filtered [DecidableEq Y] {T : Type} [CommRing T]
    (A : I → Matrix Y Y (PowerSeries T)) {l : I → ℕ} (hl : ∀ i, 0 < l i)
    (hA : ∀ i x y, X ^ l i ∣ (A i - 1) x y)
    {q : I → ℕ} (hq : ∀ i, m / l i ≤ q i) (u v) :
    Clock.Filtered q (cut (frame k m A) u v) := by
  have he : cut (frame k m A) u v =
      if (v:ℕ) ≤ u then (rep k A).map (coeff ((u:ℕ)-v)) else 0 := by
    ext
    rw [cut_apply, frame, jetMat_apply]
    split <;> rfl
  rw [he]
  split
  · refine (k.filtered_yLift_coeff (M := fun i => (A i)ᵀ) hl ?_ _).mono (fun i =>
      (Nat.div_le_div_right ((Nat.sub_le ..).trans u.isLt.le)).trans (hq i))
    intro i x y
    simpa [one_apply, eq_comm] using hA i y x
  · exact Clock.Filtered.zero

lemma frame_map (A : I → Matrix Y Y (PowerSeries R)) (f : R →+* S) :
    (frame k m A).map f = frame k m (fun i => (A i).map (PowerSeries.map f)) := by
  rw [frame, ←jetMat_map, rep_map, frame]

open Topology
variable {α : Type*} {l : Filter α}

lemma tendsto_matrix_iff {ι κ T : Type*} [TopologicalSpace T]
    {f : α → Matrix ι κ T} {g : Matrix ι κ T} :
    Tendsto f l (𝓝 g) ↔ ∀ i j, Tendsto (fun a => f a i j) l (𝓝 (g i j)) := by
  refine (tendsto_pi_nhds (f := fun a i j => f a i j) (g := fun i j => g i j)).trans ?_
  exact forall_congr' fun _ => tendsto_pi_nhds

open PowerSeries.WithPiTopology in
lemma frame_tendsto {A : α → I → Matrix Y Y (PowerSeries R)}
    {B : I → Matrix Y Y (PowerSeries R)} (f : R →+* ℂ)
    (h : ∀ i x y n, Tendsto (fun a => f (PowerSeries.coeff n (A a i x y))) l
      (𝓝 (f (PowerSeries.coeff n (B i x y))))) :
    Tendsto (fun a => (frame k m (A a)).map f) l (𝓝 ((frame k m B).map f)) := by
  rw [tendsto_matrix_iff]
  intro u v
  simp only [frame_map]
  simp only [frame, jetMat_apply]
  split
  · refine (tendsto_iff_coeff_tendsto ..).mp (rep_tendsto ?_ _ _) _
    intro i x y
    rw [tendsto_iff_coeff_tendsto]
    simpa using h i x y
  · exact tendsto_const_nhds

end Frames

/-! ## Clearing a frame -/

def Paid {ι κ : Type*} (b : ℝ) (A : Matrix ι κ qbar) : Prop :=
  ∃ d, Den b d ∧ ∀ u v, IsIntegral ℤ (d * A u v)

namespace Paid

variable {ι κ κ' ι' : Type*} {A : Matrix ι κ qbar} {a b : ℝ}

lemma mono (h : Paid a A) (hle : a ≤ b) : Paid b A :=
  let ⟨d,hd,hA⟩ := h
  ⟨d, hd.mono hle, hA⟩

lemma integral (h : ∀ u v, IsIntegral ℤ (A u v)) : Paid 0 A :=
  ⟨1, Den.one, fun u v => (one_mul (A u v)).symm ▸ h u v⟩

lemma one [DecidableEq ι] : Paid 0 (1 : Matrix ι ι qbar) := by
  apply integral
  intro u v
  rw [one_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma add {B} (hA : Paid a A) (hB : Paid b B) : Paid (a+b) (A+B) := by
  obtain ⟨d,hd,hA⟩ := hA
  obtain ⟨e,he,hB⟩ := hB
  refine ⟨d*e, hd.mul he, fun u v => ?_⟩
  rw [Matrix.add_apply, mul_add, mul_assoc d e (B u v), mul_comm d e, mul_assoc]
  exact (he.integral.mul (hA u v)).add (hd.integral.mul (hB u v))

lemma mul [Fintype κ] {B : Matrix κ κ' qbar} (hA : Paid a A) (hB : Paid b B) :
    Paid (a+b) (A*B) := by
  obtain ⟨d,hd,hA⟩ := hA
  obtain ⟨e,he,hB⟩ := hB
  refine ⟨d*e, hd.mul he, fun u v => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ (fun i _ => ?_)
  rw [mul_mul_mul_comm]
  exact (hA u i).mul (hB i v)

/-- Entries copied or zero. -/
lemma transport (h : Paid a A) (B : Matrix ι' κ' qbar)
    (hB : ∀ u v, B u v = 0 ∨ ∃ x y, B u v = A x y) : Paid a B := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d, hd, fun u v => ?_⟩
  rcases hB u v with h0|⟨x,y,h1⟩
  · rw [h0, mul_zero]; exact isIntegral_zero
  · rw [h1]; exact h x y

end Paid

section FramePay
open PowerSeries

variable (k) (m : ℕ) [DecidableEq I]

private def Grade (d : qbar) (n : ℕ) (z : PowerSeries qbar) : Prop :=
  ∀ j, IsIntegral ℤ (d^n * coeff j z)

private lemma frame_single_paid (i : I) (A : I → Matrix Y Y (PowerSeries qbar))
    {d : qbar} {b : ℝ} (hd : Den b d)
    (h : ∀ j x y, Grade d (if j = i then 1 else 0) (A j x y)) :
    Paid (k.total i * b) (frame k m A) := by
  refine ⟨_, hd.pow _, fun u v => ?_⟩
  rw [frame, jetMat_apply]
  split
  case isFalse => rw [mul_zero]; exact isIntegral_zero
  refine k.yLift_graded (Grade d) ?_ ?_ ?_ ?_ ?_ i (fun j x y => h j y x) u.1 v.1 _
  · intro n j
    rw [map_zero, mul_zero]
    exact isIntegral_zero
  · intro j
    rw [pow_zero, one_mul, coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · intro _ _ _ ha hb j
    rw [map_add, mul_add]
    exact (ha j).add (hb j)
  · intro _ _ _ _ ha hb j
    rw [pow_add, coeff_mul, Finset.mul_sum]
    refine IsIntegral.sum _ (fun _ _ => ?_)
    rw [mul_mul_mul_comm]
    exact (ha _).mul (hb _)
  · intro l n _ ha hle j
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact (hd.integral.pow _).mul (ha j)

omit [DecidableEq I] in
lemma frame_paid (A : I → Matrix Y Y (PowerSeries qbar)) (b : I → ℝ)
    (h : ∀ i, ∃ d, Den (b i) d ∧ ∀ x y n, IsIntegral ℤ (d * coeff n (A i x y))) :
    Paid (∑ i, k.total i * b i) (frame k m A) := by
  classical
  let F (s : Finset I) (i : I) := if i ∈ s then A i else 1
  suffices ∀ s, Paid (∑ i ∈ s, k.total i * b i) (frame k m (F s)) by
    have hu : F Finset.univ = A := by funext i; simp [F]
    exact hu ▸ this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show F ∅ = 1 by funext i; simp [F], frame_one]
    exact Paid.one
  | insert i s hi ih =>
    have hf : F (insert i s) = F {i} * F s := by
      funext j
      by_cases hji : j = i
      · simp [F, hji, hi]
      · simp [F, hji]
    rw [Finset.sum_insert hi, hf, frame_mul]
    obtain ⟨d,hd,h⟩ := h i
    refine Paid.mul (frame_single_paid k m i _ hd ?_) ih
    intro j x y n
    by_cases hji : j = i
    · simpa [F, hji] using h x y n
    · simp only [F, Finset.mem_singleton, ite_eq_right hji, pow_zero, one_mul, one_apply]
      split
      · rw [coeff_one]
        split
        · exact isIntegral_one
        · exact isIntegral_zero
      · rw [map_zero]
        exact isIntegral_zero

end FramePay

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
