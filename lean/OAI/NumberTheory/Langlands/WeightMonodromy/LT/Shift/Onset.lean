module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Trial
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tape
import OAI.NumberTheory.Langlands.PagesOverlap

/-! Helpers to pass unit-sized trials to a macroscopic session. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open _root_.Filter Panel Real
open scoped Topology

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
variable {S : Session U Ω} {A : ℝ}

structure Bound (S : Session U Ω) (A : ℝ) : Prop where
  cap (i) : (S.P i).rate * log (Nat.card (Ω i)) ≤ A
  norm (i) : len (S.C i) (S.X i) = 1

namespace Bound

open Geometry.Langlands

variable {ι : τ → Type} (B : Bound S A)
include B

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
lemma bound (i : τ) (z : BookPoint (Ω i)) (h : z.energy ≤ log (Nat.card (Ω i))) :
    (S.P i).amp z ≤ √A :=
  sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h (S.P i).rate_nonneg).trans (B.cap i))

lemma pos (r : ∀ i, ι i → Reading (Ω i)) :
    S.Calm (fun i j => (r i j).point) :=
  ⟨_, .of_forall fun _ => ⟨sqrt_nonneg A, fun _ => B.bound _ _ (read_bound _)⟩⟩

lemma neg (r : ∀ i, ι i → Reading (Ω i)) :
    S.Calm (fun i j => (r i j).negPoint) :=
  ⟨_, .of_forall fun _ => ⟨sqrt_nonneg A, fun _ => B.bound _ _ (neg_bound _)⟩⟩

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
lemma mild {v} (h : ∀ i, (v i).energy ≤ log (Nat.card (Ω i))) : S.Mild v :=
  ⟨_, .of_forall fun i => B.bound _ _ (h i)⟩

lemma global (r : ∀ i, Reading (Ω i)) :
    S.Mild (fun i => (r i).point) :=
  B.mild fun _ => read_bound _

lemma full : S.Mild (fun _ => BookPoint.const 1) :=
  B.mild fun _ => by rw [← Reading.point_top]; exact read_bound _

lemma back : S.Mild (fun _ => BookPoint.const (-1)) :=
  B.mild fun _ => by rw [← Reading.negPoint_bot]; exact neg_bound _

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
lemma mass : S.mass = 1 :=
  S.mass_eq (tendsto_const_nhds.congr fun i => (B.norm i).symm)

variable [Session.API]

omit B [Session.API] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
private lemma flip (i) (Y : S.C i) (v) :
    pairing ((S.P i).book Y v) ((S.P i).book Y (BookPoint.const (-1))) =
    -pairing ((S.P i).book Y v) ((S.P i).book Y (BookPoint.const 1)) := by
  obtain ⟨_, _, p, x, rfl⟩ := v.exists_page
  rw [← p.point_const, ← p.point_const, Book.pairing_point, Book.pairing_point,
    ← mul_neg, ← Page.dot_neg_right]
  rfl

lemma opposite : ConeOpposite (S.book (fun _ => BookPoint.const 1))
    (S.book (fun _ => BookPoint.const (-1))) := by
  refine S.book_opp B.full B.back (.of_forall fun i Y => ?_)
  rw [ConeOpposite, ← Book.map_shift]
  have e : (BookPoint.const 1 : BookPoint (Ω i)).shift (-1) = 0 := by ext; simp [BookPoint.cut_const]
  rw [e, Book.map_zero]

variable {L : S.Layouts ι} [∀ i, Finite (ι i)]

lemma pair_const (hL : S.Clean L) {x} (hx : S.Calm x) {w} (hw : S.Mild w)
    {b : ℝ} {e : τ → ℝ} (he : Tendsto e U.f (𝓝 0))
    (h : ∀ i j Y, |pairing ((S.P i).book Y (x i j)) ((S.P i).book Y (w i)) -
      len _ Y * b| ≤ len _ Y * e i) :
    pairing (S.eval L x) (S.book w) = b := by
  rw [← S.spec.eval_book hL hw, ← one_mul b, ← B.mass]
  have ht : Tendsto (fun i => b - e i) U.f (𝓝 b) := by
    simpa using he.const_sub b
  have ht' : Tendsto (fun i => b + e i) U.f (𝓝 b) := by
    simpa using he.const_add b
  refine le_antisymm
    (S.eval_pair_upper hL hx hw.calm ht' (.of_forall fun i j Y => ?_))
    (S.eval_pair_lower hL hx hw.calm ht (.of_forall fun i j Y => ?_))
  · linear_combination (abs_le.mp (h i j Y)).2
  · linear_combination (abs_le.mp (h i j Y)).1

variable {J : Type} {κ : J → τ → Type} [∀ j i, Finite (κ j i)] {L : ∀ j, S.Layouts (κ j)}
  {e : τ → ℝ}

lemma sides [BookAPI] (hL : ∀ j, S.Clean (L j)) (he : Tendsto e U.f (𝓝 0))
    (r : ∀ j i, κ j i → Reading (Ω i)) {b : ℝ}
    (fee : ∀ j i a, |(S.P i).rate * (r j i a).negPoint.energy - b| ≤ e i) :
    Sides
      (fun j => S.eval (L j) (fun i a => (r j i a).negPoint))
      (fun j => S.eval (L j) (fun i a => (r j i a).point))
      (S.book (fun _ => BookPoint.const 1)) (S.book (fun _ => BookPoint.const (-1))) b := by
  have pay (j) : pairing (S.eval (L j) (fun i a => (r j i a).negPoint))
      (S.book (fun _ => BookPoint.const (-1))) = b := by
    refine B.pair_const (hL j) (B.neg _) B.back he (fun i a Y => ?_)
    rw [flip, Book.pairing_neg_full, neg_neg, book_rate, mul_assoc, ← mul_sub, abs_mul,
      abs_of_nonneg ((len _).nonneg _)]
    exact mul_le_mul_of_nonneg_left (fee j i a) ((len _).nonneg _)
  refine ⟨B.opposite, fun j => ⟨B.opposite, ?_⟩, fun j => (pairing_comm ..).trans (pay j),
    fun j => ?_⟩
  · rw [pay j, ← eq_neg_iff_add_eq_zero]
    refine B.pair_const (hL j) (B.neg _) B.full he fun i a Y => ?_
    rw [Book.pairing_neg_full, book_rate, mul_assoc, ← mul_neg, ← mul_sub, neg_sub_neg, abs_mul, abs_sub_comm,
      abs_of_nonneg ((len _).nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (fee j i a) ((len _).nonneg Y)
  · rw [← S.spec.eval_book (hL j) B.full]
    symm
    refine S.eval_add (hL j) (B.neg _) B.full.calm (B.pos _) (.of_forall fun i a Y => ?_)
    rw [← Book.map_shift]
    congr 1; ext; simp [Reading.negPoint]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma support [Session.FrameAPI] [Fintype J]
    (L : ∀ i, J → Rail (S.X i)) (hL : ∀ j, S.Clean (fun i => (L i j).map))
    {x : ∀ i j, (L i j).ι → BookPoint (Ω i)} (hx : ∀ j, S.Calm (fun i => x i j))
    {w} (hw : S.Mild w) (he : Tendsto e U.f (𝓝 0))
    {dir : StairSide} (f : ∀ i, FrameSlide K (e i) (S.P i) dir (L i) (x i) (w i)) :
    FrameSupport (fun j => S.eval (fun i => (L i j).map) (fun i => x i j)) (S.book w) := by
  refine Session.FrameAPI.support S dir (k := fun i => (f i).k) (fun i => (f i).s)
    (fun j i => (L i j).map) (fun j i => (f i).d j) ?_ (B.global _) hL
    (.of_forall fun i => (f i).basis) (fun j => ?_) ?_
  · refine squeeze_zero (fun i => ?_) (fun i => ?_) he
    · have := (S.P i).rate_nonneg; positivity
    · simpa using (f i).noise
  · rw [← S.spec.eval_book (hL j) (B.global _)]
    exact S.eval_add (hL j) (hx j) (B.global _).calm (B.pos _)
      (.of_forall fun i => (f i).add j)
  · exact S.book_add (B.global _) hw (B.global _) (.of_forall fun i => (f i).offset)

end Bound

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
lemma clean {e : τ → ℝ} (he : Tendsto e U.f (𝓝 0)) {ι : τ → Type} {L : S.Layouts ι}
    (h : ∀ i, (L i).defect (len _) ≤ e i) : S.Clean L :=
  squeeze_zero (fun i => (L i).pack.defect_nonneg _) h he

omit [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
lemma refines {e : τ → ℝ} (he : Tendsto e U.f (𝓝 0)) {ι κ : τ → Type}
    {L : S.Layouts ι} {M : S.Layouts κ} {f : ∀ i, ι i → κ i}
    (h : ∀ i, (L i).Refines (len _) (M i) (f i) (e i)) : S.Refines L M f := by
  intro ε hε
  exact (he.eventually (ge_mem_nhds hε)).mono (fun i hi => (h i).mono hi)

variable [BookAPI]

lemma book_len_zero (i) {Y : S.C i} (h : len _ Y = 0) (z) :
    (S.P i).book Y z = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, Book.dist_zero_sq, book_rate, h]; simp

variable [Session.API] {ι : τ → Type} [∀ i, Fintype (ι i)] {L : S.Layouts ι} {e : τ → ℝ}

lemma pair_nn (he : Tendsto e U.f (𝓝 0)) (hL : S.Clean L)
    {x y} (hx : S.Calm x) (hy : S.Calm y)
    (h : ∀ i j, 0 < rk ((L i).split.block j) → ∀ Y, -(len _ Y * e i) ≤
      pairing ((S.P i).book Y (x i j)) ((S.P i).book Y (y i j))) :
    0 ≤ pairing (S.eval L x) (S.eval L y) := by
  rw [← mul_zero S.mass]
  refine le_of_tendsto_of_tendsto (hL.blocks.mul (show Tendsto (fun i => -e i) U.f (𝓝 0) from
    by simpa using he.neg)) (S.spec.pair hL hx hy) ?_
  simp only [Finset.sum_mul]
  exact .of_forall fun i => Finset.sum_le_sum fun j _ => by
    unfold Session.localBook
    rcases ((len _).nonneg ((L i).split.block j).obj).eq_or_lt with z|p
    · rw [book_len_zero _ z.symm, ← z, zero_mul, zero_pairing]
    · rw [mul_neg]
      exact h i j p _

lemma close (he : Tendsto e U.f (𝓝 0)) (hL : S.Clean L)
    {x y} (hx : S.Calm x) (hy : S.Calm y)
    (h : ∀ᶠ i in U.f, ∀ j, 0 < rk ((L i).split.block j) → ∀ Y,
      dist ((S.P i).book Y (x i j)) ((S.P i).book Y (y i j)) ^ 2 ≤ len _ Y * e i) :
    S.eval L x = S.eval L y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  have g := S.spec.dist_add hL hx S.calm_zero hy
  simp only [Session.localBook, Book.map_zero, S.eval_zero hL, coneAdd_zero] at g
  rw [← mul_zero S.mass]
  refine le_of_tendsto_of_tendsto g (hL.blocks.mul he) ?_
  simp only [Finset.sum_mul]
  filter_upwards [h] with i hi
  refine Finset.sum_le_sum fun j _ => ?_
  rcases ((len _).nonneg ((L i).split.block j).obj).eq_or_lt with z|p
  · rw [book_len_zero _ z.symm, book_len_zero _ z.symm, ← z]; simp
  · exact hi j p _

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
