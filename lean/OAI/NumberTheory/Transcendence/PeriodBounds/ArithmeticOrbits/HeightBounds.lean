module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.SmallBasis
import Mathlib.NumberTheory.Height.NumberField
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Low-height arithmetic and linear algebra

Quiet/Cheap API (*Arithmetic estimates* §4), complementing existing ultrafilter-scale
arithmetic (e.g. PeriodRelations, IteratedPeriods). Over general filters.
Linear algebra via full-rank minors (MatrixApprox.Factor;
minor theory credits also Shared.Rank).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

noncomputable section

open Filter Matrix

public section

variable {Ω I J K : Type*} {l : Filter Ω} {k : Ω → ℝ}

/-- Convenience for side conditions. -/
class Grows (l : Filter Ω) (k : Ω → ℝ) : Prop where
  grows : Tendsto k l atTop

namespace Quiet

variable {A B : Type*}

lemma mono [Norm A] [Norm B] {x : Ω → A} (hx : Quiet l k x) {y : Ω → B}
    (h : ∀ᶠ n in l, ‖y n‖ ≤ ‖x n‖) : Quiet l k y :=
  fun ε he => (h.and (hx ε he)).mono fun _ h => h.1.trans h.2

lemma norm [Norm A] {x : Ω → A} (hx : Quiet l k x)
    (h : ∀ a : A, 0 ≤ ‖a‖) : Quiet l k (fun n => ‖x n‖) :=
  hx.mono (Eventually.of_forall fun n => by simp [abs_of_nonneg (h _)])

lemma congr [Norm A] {x y : Ω → A} (hx : Quiet l k x) (e : x =ᶠ[l] y) : Quiet l k y :=
  hx.mono (e.mono fun _ h => by rw [h])

lemma max {x y : Ω → ℝ} (hx : Quiet l k x) (hy : Quiet l k y) :
    Quiet l k (fun n => max (x n) (y n)) := by
  intro ε he
  filter_upwards [hx ε he, hy ε he] with n h j
  rcases le_total (x n) (y n) with a|a
  · rwa [max_eq_right a]
  · rwa [max_eq_left a]

variable [Grows l k]

lemma const [Norm A] (a : A) : Quiet l k (fun _ => a) :=
  fun _ he => ((tendsto_rpow_atTop he).comp Grows.grows).eventually (eventually_ge_atTop _)

lemma mul [NonUnitalSeminormedRing A] {x y : Ω → A} (hx : Quiet l k x) (hy : Quiet l k y) :
    Quiet l k (fun n => x n * y n) := by
  intro ε he
  have h := half_pos he
  filter_upwards [hx _ h, hy _ h, (Grows.grows (k := k)).eventually (eventually_gt_atTop 0)]
    with n a b c
  apply (norm_mul_le _ _).trans
  rw [← add_halves ε, Real.rpow_add c]
  gcongr

lemma add [SeminormedAddCommGroup A] {x y : Ω → A} (hx : Quiet l k x) (hy : Quiet l k y) :
    Quiet l k (fun n => x n + y n) := by
  apply ((const (2:ℝ)).mul ((hx.norm (fun _ => norm_nonneg _)).max
    (hy.norm fun _ => norm_nonneg _))).mono
  refine Eventually.of_forall fun n => (norm_add_le _ _).trans
    (le_trans ?_ (le_abs_self _))
  rw [two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

end Quiet

lemma qh_nonneg (q : ℚ) : 0 ≤ qh q := by unfold qh; positivity

lemma cheap_iff (x : Ω → ℚ) :
    Cheap l k x ↔ Quiet l k (fun n => qh (x n)) := by
  simp only [Quiet, Cheap, Real.norm_eq_abs, abs_of_nonneg (qh_nonneg _)]

lemma Cheap.qh {x : Ω → ℚ} (hx : Cheap l k x) :
    Quiet l k (fun n => qh (x n)) :=
  (cheap_iff x).mp hx

private lemma subpowerHeight_of_bound {x : Ω → ℚ} {b : Ω → ℝ}
    (hb : Quiet l k b) (h : ∀ n, qh (x n) ≤ b n) : Cheap l k x :=
  fun ε he => (hb ε he).mono fun n hn => (h n).trans ((le_abs_self _).trans hn)

private lemma qh_eq (q : ℚ) : qh q = Height.mulHeight₁ q := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max]; rfl

namespace Cheap

variable {x y : Ω → ℚ}

lemma congr (hx : Cheap l k x) (e : x =ᶠ[l] y) : Cheap l k y :=
  (cheap_iff _).mpr (hx.qh.congr (e.mono fun _ h => congrArg ArithmeticOrbits.qh h))

lemma neg (hx : Cheap l k x) : Cheap l k (fun n => -x n) :=
  subpowerHeight_of_bound hx.qh fun n => by simp [qh_eq]

lemma inv (hx : Cheap l k x) : Cheap l k (fun n => (x n)⁻¹) :=
  subpowerHeight_of_bound hx.qh fun n => by rw [qh_eq, qh_eq, Height.mulHeight₁_inv]

lemma num (hx : Cheap l k x) : Quiet l k (fun n => (x n).num) :=
  hx.qh.mono <| Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (qh_nonneg _)]
    simp [ArithmeticOrbits.qh, Int.norm_eq_abs]

lemma den (hx : Cheap l k x) : Quiet l k (fun n => ((x n).den : ℤ)) :=
  hx.qh.mono <| Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (qh_nonneg _)]
    simp [ArithmeticOrbits.qh]

lemma cast_int {x : Ω → ℤ} (hx : Cheap l k (fun n => x n)) : Quiet l k x := by
  simpa using hx.num

variable [Grows l k]

lemma const (a : ℚ) : Cheap l k (fun _ => a) :=
  (cheap_iff _).mpr (Quiet.const _)

lemma add (hx : Cheap l k x) (hy : Cheap l k y) : Cheap l k (fun n => x n + y n) :=
  subpowerHeight_of_bound (((Quiet.const ((2:ℝ) ^ Height.totalWeight ℚ)).mul hx.qh).mul hy.qh)
    fun n => by simp only [qh_eq]; exact Height.mulHeight₁_add_le _ _

lemma sub (hx : Cheap l k x) (hy : Cheap l k y) : Cheap l k (fun n => x n - y n) :=
  (hx.add hy.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg ..).symm)

lemma mul (hx : Cheap l k x) (hy : Cheap l k y) : Cheap l k (fun n => x n * y n) :=
  subpowerHeight_of_bound (hx.qh.mul hy.qh) fun n => by
    simp only [qh_eq]; exact Height.mulHeight₁_mul_le _ _

lemma sum {x : Ω → I → ℚ} (h : ∀ i, Cheap l k (fun n => x n i)) (s : Finset I) :
    Cheap l k (fun n => ∑ i ∈ s, x n i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

lemma prod {x : Ω → I → ℚ} (h : ∀ i, Cheap l k (fun n => x n i)) (s : Finset I) :
    Cheap l k (fun n => ∏ i ∈ s, x n i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (h i).mul ih

end Cheap

lemma Cheap.pick [Finite I] {x : I → Ω → ℚ}
    (h : ∀ i, Cheap l k (x i)) {y : Ω → ℚ} (hy : ∀ᶠ n in l, ∃ i, y n = x i n) : Cheap l k y := by
  intro ε he
  filter_upwards [hy, eventually_all.mpr fun i => h i ε he] with n h j
  obtain ⟨i, e⟩ := h
  rw [e]
  exact j i

lemma Quiet.int [Grows l k] {x : Ω → ℤ} (hx : Quiet l k x) : Cheap l k (fun n => x n) :=
  subpowerHeight_of_bound ((hx.norm (fun _ => norm_nonneg _)).max (Quiet.const 1)) fun n => by
    simp [qh, Int.norm_eq_abs]

namespace SubpowerHeightMatrix

variable {M N : Ω → Matrix I J ℚ}

lemma congr (h : SubpowerHeightMatrix l k M) (e : M =ᶠ[l] N) : SubpowerHeightMatrix l k N :=
  fun i j => (h i j).congr (e.mono fun _ eq => congrArg (fun A => A i j) eq)

lemma pick [Finite K] {M : K → Ω → Matrix I J ℚ} (h : ∀ a, SubpowerHeightMatrix l k (M a))
    (e : ∀ᶠ n in l, ∃ a, N n = M a n) : SubpowerHeightMatrix l k N :=
  fun i j => Cheap.pick (fun a => h a i j) (e.mono fun _ ⟨a,e⟩ =>
    ⟨a, congrArg (fun A => A i j) e⟩)

lemma submatrix {I' J' : Type*} (h : SubpowerHeightMatrix l k M) (p : I' → I) (q : J' → J) :
    SubpowerHeightMatrix l k (fun n => (M n).submatrix p q) :=
  fun i j => h (p i) (q j)

variable [Grows l k]

lemma const (M : Matrix I J ℚ) : SubpowerHeightMatrix l k (fun _ => M) :=
  fun _ _ => Cheap.const _

lemma add (h : SubpowerHeightMatrix l k M) (j : SubpowerHeightMatrix l k N) :
    SubpowerHeightMatrix l k (fun n => M n + N n) := fun _ _ => (h _ _).add (j _ _)

lemma sub (h : SubpowerHeightMatrix l k M) (j : SubpowerHeightMatrix l k N) :
    SubpowerHeightMatrix l k (fun n => M n - N n) := fun _ _ => (h _ _).sub (j _ _)

lemma mul [Fintype J] {N : Ω → Matrix J K ℚ} (h : SubpowerHeightMatrix l k M)
    (j : SubpowerHeightMatrix l k N) : SubpowerHeightMatrix l k (fun n => M n * N n) := by
  intro i a
  simp_rw [mul_apply]
  apply Cheap.sum
  exact fun _ => (h _ _).mul (j _ _)

lemma int {M : Ω → Matrix I J ℤ} (h : SubpowerNormMatrix l k M) :
    SubpowerHeightMatrix l k (fun n => (M n).map (Int.castRingHom ℚ)) :=
  fun i j => (h i j).int

variable [Fintype I]

lemma det [DecidableEq I] {M : Ω → Matrix I I ℚ}
    (h : SubpowerHeightMatrix l k M) : Cheap l k (fun n => (M n).det) := by
  simp_rw [det_apply']
  apply Cheap.sum
  intro σ
  apply (Cheap.const _).mul
  apply Cheap.prod
  exact fun i => h (σ i) i

lemma inv [DecidableEq I] {M : Ω → Matrix I I ℚ} (h : SubpowerHeightMatrix l k M) :
    SubpowerHeightMatrix l k (fun n => (M n)⁻¹) := by
  intro i j
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  apply h.det.inv.mul
  apply det
  intro a b
  by_cases e : a = j
  · simp_rw [e, updateRow_self]; exact Cheap.const _
  · simp_rw [updateRow_ne e]; exact h a b

variable [Fintype J]

open MatrixApprox in
/-- Generalized inverse of low height. Use `A B A = A` to solve any
solvable system by applying B. -/
lemma subpower_generalizedInverse (h : SubpowerHeightMatrix l k M) :
    ∃ N : Ω → Matrix J I ℚ, SubpowerHeightMatrix l k N ∧ ∀ n, M n * N n * M n = M n := by
  let T := Σ d : Fin (Fintype.card I + 1), (Fin d.val → I) × (Fin d.val → J)
  let N (t : T) (n : Ω) := basisMap ℚ t.2.2 * ((M n).submatrix t.2.1 t.2.2)⁻¹
    * (basisMap ℚ t.2.1)ᵀ
  have b (n) : ∃ t : T, M n * N t n * M n = M n := by
    obtain ⟨f,g,r⟩ := ((M n).le_rank_iff_minor _).mp le_rfl
    refine ⟨⟨⟨_, Nat.lt_succ_of_le (M n).rank_le_card_height⟩, f, g⟩, ?_⟩
    simp only [N]
    rw [← Matrix.mul_assoc (M n), ← Matrix.mul_assoc (M n), mul_basisMap,
      Matrix.mul_assoc _ _ (M n), basisMap_transpose_mul]
    exact skeleton (by simp) r
  choose t ht using b
  refine ⟨fun n => N (t n) n, pick (M := N) ?_ (Eventually.of_forall fun n => ⟨t n,rfl⟩), ht⟩
  intro
  exact ((const _).mul (h.submatrix _ _).inv).mul (const _)

open MatrixApprox in
lemma range (h : SubpowerHeightMatrix l k M) :
    SubpowerHeightSpace l k (fun n => (M n).mulVecLin.range) := by
  obtain ⟨P,hP,e⟩ := h.subpower_generalizedInverse
  refine ⟨_, h.mul hP, Eventually.of_forall fun n => le_antisymm
    ((range_le_iff_exists_mul ..).mpr ⟨_,rfl⟩)
    ((range_le_iff_exists_mul ..).mpr ⟨_,e n⟩)⟩

-- as OAI.LinearAlgebra.Matrix.IsColumnSkeleton.range_kernel
lemma ker (h : SubpowerHeightMatrix l k M) :
    SubpowerHeightSpace l k (fun n => (M n).mulVecLin.ker) := by
  classical
  obtain ⟨P,hP,e⟩ := h.subpower_generalizedInverse
  refine ⟨_, (const 1).sub (hP.mul h), Eventually.of_forall fun n => le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    change M n *ᵥ (1 - P n * M n) *ᵥ x = 0
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e,
      sub_self, zero_mulVec]
  · intro x (hx : M n *ᵥ x = 0)
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx,
      mulVec_zero, sub_zero]

end SubpowerHeightMatrix

lemma Cheap.clear [Grows l k] [Finite I] {x : Ω → I → ℚ}
    (h : ∀ i, Cheap l k (fun n => x n i)) :
    ∃ d : Ω → ℤ, Quiet l k d ∧ (∀ n, 0 < d n) ∧
      ∀ n i, ∃ z : ℤ, d n * x n i = (z : ℚ) := by
  let := Fintype.ofFinite I
  let d (n) : ℤ := ∏ i, ((x n i).den : ℤ)
  refine ⟨d, Cheap.cast_int ?_, fun n => ?_, fun n i => ?_⟩
  · simp only [d, Int.cast_prod]; exact Cheap.prod (fun i => (h i).den.int) _
  · exact Finset.prod_pos fun i _ => by exact_mod_cast (x n i).den_pos
  · obtain ⟨m,e⟩ : ((x n i).den : ℤ) ∣ d n := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨m * (x n i).num, ?_⟩
    rw [e, mul_comm _ m, Int.cast_mul, mul_assoc]
    simp

lemma SubpowerHeightMatrix.clear [Grows l k] [Finite I] [Finite J] {M : Ω → Matrix I J ℚ}
    (h : SubpowerHeightMatrix l k M) :
    ∃ (d : Ω → ℤ) (N : Ω → Matrix I J ℤ), Quiet l k d ∧ SubpowerNormMatrix l k N ∧
      (∀ n, 0 < d n) ∧ ∀ n, (N n).map (Int.castRingHom ℚ) = (d n : ℚ) • M n := by
  obtain ⟨d,hd,p,e⟩ := Cheap.clear (fun i : I × J => h i.1 i.2)
  choose z ez using e
  refine ⟨d, fun n => of (fun i j => z n (i,j)), hd, fun i j => ?_, p, fun n => ext
    fun i j => (ez n (i,j)).symm⟩
  exact Cheap.cast_int ((hd.int.mul (h i j)).congr (Eventually.of_forall fun n => ez n (i,j)))

/-- Equivalently, generated by low height integer columns. -/
lemma subpowerHeightSpace_iff [Grows l k] [Fintype I] (U : Ω → Submodule ℚ (I → ℚ)) :
    SubpowerHeightSpace l k U ↔
      ∃ N : Ω → Matrix I I ℤ, SubpowerNormMatrix l k N ∧
        ∀ᶠ n in l, Submodule.span ℚ (Set.range (fun i j => (N n j i : ℚ))) = U n := by
  constructor
  · rintro ⟨M,h,e⟩
    obtain ⟨d,N,-,w,p,eq⟩ := h.clear
    refine ⟨N,w, ?_⟩
    filter_upwards [e] with n en
    rw [← en]
    change Submodule.span ℚ (Set.range ((N n).map (Int.castRingHom ℚ)).col) = _
    rw [eq, ← range_mulVecLin]
    simp
    exact LinearMap.range_smul _ _ (by exact_mod_cast (p n).ne')
  · rintro ⟨N,h,e⟩
    exact ⟨_, SubpowerHeightMatrix.int h, e.mono fun n en => by rw [range_mulVecLin]; exact en⟩

end
end
end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
