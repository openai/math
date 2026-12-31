module

public import OAI.NumberTheory.Langlands.Panel.PanelLeft
public import OAI.NumberTheory.Langlands.CAT0Sector
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.EvalBasic
public import OAI.NumberTheory.Langlands.Book.Book
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.Split.SplitLength
public import OAI.NumberTheory.Langlands.Grading.GradeMono
public import OAI.NumberTheory.Langlands.AF.AFTransport
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

/-!
# Finite evaluation estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Panel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable (P : Panel Ω C D) {X : C}
variable {ι κ σ : Type}
variable [EvalAPI]

section Split

theorem eval_split_pair [Fintype ι] (S : Split X ι) (x y : ι → BookPoint Ω) :
    pairing (P.eval S.layout x) (P.eval S.layout y) =
      ∑ i, pairing (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i)) := by
  rw [P.evalSpec.split, P.evalSpec.split, P.evalSpec.mix_pair]

theorem eval_split_pair_ge [Fintype ι] (S : Split X ι) (x y : ι → BookPoint Ω)
    {L : ℝ} (h : ∀ i Y, len C Y * L ≤ pairing (P.book Y (x i)) (P.book Y (y i))) :
    len C X * L ≤ pairing (P.eval S.layout x) (P.eval S.layout y) := by
  rw [P.eval_split_pair, S.len_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i _

theorem eval_split_add [Fintype ι] (S : Split X ι) (x y z : ι → BookPoint Ω)
    (h : ∀ i Y, coneAdd (P.book Y (x i)) (P.book Y (y i)) = P.book Y (z i)) :
    coneAdd (P.eval S.layout x) (P.eval S.layout y) = P.eval S.layout z := by
  have hz : P.mix S (fun _ => 0) = 0 := by rw [← P.evalSpec.split, P.evalSpec.split_const]; simp
  rw [P.evalSpec.split, P.evalSpec.split, P.evalSpec.split]
  simpa [hz, h, coneAdd_zero, dist_eq_zero] using P.evalSpec.mix_dist_add S x y z (fun _ => 0)

theorem eval_split_norm [BookAPI] [Fintype ι] (S : Split X ι) {x : ι → BookPoint Ω}
    {A : ℝ} (hx : P.Calm x A) (hl : len C X ≤ 1) :
    dist (P.eval S.layout x) 0 ≤ A := by
  apply le_of_sq_le_sq _ hx.1
  rw [← pairing_self, P.eval_split_pair]
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) hl)
  rw [S.len_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pairing_self, Book.dist_zero_sq, book_rate, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((P.amp_le_iff _ _).mp (hx.2 i)).2 ((len C).nonneg _)

end Split

variable {η A B : ℝ}

theorem eval_dist_book [Finite ι] {L : Layout X ι} (hL : L.Fine η)
    {z : BookPoint Ω} (hz : P.amp z ≤ A) :
    dist (P.eval L (fun _ => z)) (P.book X z) ≤ evalConst * η * A := by
  have h := P.evalSpec.refines hL (.trivial hL.pos hL.one hL.size)
    (L.refines_triv hL.defect) (P.calm_const hz)
  rwa [Layout.triv, P.evalSpec.split_const] at h

theorem eval_aligns [Finite ι] {L M : Layout X ι} (hL : L.Fine η) (hM : M.Fine η)
    (hr : L.Aligns (len C) M (η ^ 4)) {x : ι → BookPoint Ω} (hx : P.Calm x A) :
    dist (P.eval L x) (P.eval M x) ≤ evalConst * η * A :=
  P.evalSpec.refines (f := id) hL hM (by simpa [Layout.Refines]) hx

theorem eval_pair_move [Fintype σ] {L : Layout X σ}
    {x y : σ → BookPoint Ω} {u v : Score2 (Sb (P.J X))}
    (hL : L.Fine η) (hx : P.Calm x A) (hy : P.Calm y B)
    (hu : dist u 0 ≤ 1000 * A)
    (h₁ : dist (P.eval L x) u ≤ evalConst * η * A)
    (h₂ : dist (P.eval L y) v ≤ evalConst * η * B) :
    |pairing u v - ∑ i, pairing
        (P.book (L.split.block i).obj (x i)) (P.book (L.split.block i).obj (y i))| ≤
      2001 * evalConst * η * A * B := by
  have hy' := (P.evalSpec.thin hL hy).1
  rw [dist_comm] at h₁ h₂
  have t := (abs_pairing_sub_le _ _ _).trans
    (mul_le_mul h₂ hu dist_nonneg (dist_nonneg.trans h₂))
  rw [pairing_comm, pairing_comm _ u] at t
  refine ((abs_sub_le ..).trans (add_le_add t
    ((abs_sub_le ..).trans (add_le_add ((abs_pairing_sub_le ..).trans
      (mul_le_mul h₁ hy' dist_nonneg (dist_nonneg.trans h₁)))
        (P.evalSpec.pair_error hL hx hy))))).trans ?_
  exact le_of_eq (by ring)

variable [Finite ι] [Finite κ]
  {M : Layout X ι} {N : Layout X κ} {x : ι → BookPoint Ω} {y : κ → BookPoint Ω}
variable [Fintype σ] {L : Layout X σ} {f : σ → ι} {g : σ → κ}

theorem eval_pair_common
    (hL : L.Fine η) (hM : M.Fine η) (hN : N.Fine η)
    (hf : L.Refines (len C) M f (η ^ 4))
    (hg : L.Refines (len C) N g (η ^ 4))
    (hx : P.Calm x A) (hy : P.Calm y B) :
    |pairing (P.eval M x) (P.eval N y) -
      ∑ i, pairing (P.book (L.split.block i).obj (x (f i)))
        (P.book (L.split.block i).obj (y (g i)))| ≤
      2001 * evalConst * η * A * B :=
  P.eval_pair_move hL (hx.comp f) (hy.comp g) (P.evalSpec.thin hM hx).1
    (P.evalSpec.refines hL hM hf hx) (P.evalSpec.refines hL hN hg hy)

theorem eval_pair_book_ge {z : BookPoint Ω} {U : ℝ} (hU : 0 ≤ U)
    (hL : L.Fine η) {x : σ → BookPoint Ω} (hx : P.Calm x A) (hz : P.amp z ≤ B)
    (h : ∀ i Y, len C Y * U ≤ pairing (P.book Y (x i)) (P.book Y z)) :
    (len C X - η ^ 4) * U ≤ pairing (P.eval L x) (P.book X z) +
      2001 * evalConst * η * A * B := by
  have d := abs_le.mp ((L.pack.variation_le_defect _).trans hL.defect)
  refine (mul_le_mul_of_nonneg_right (show _ ≤ len C L.obj by linarith) hU).trans ?_
  rw [L.split.len_eq, Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => h i _).trans ?_
  have := (abs_le.mp (P.eval_pair_move hL hx (P.calm_const hz) (P.evalSpec.thin hL hx).1
    (by rw [dist_self]; exact mul_nonneg (mul_nonneg evalConst_pos.le hL.pos.le) hx.1)
    (P.eval_dist_book hL hz))).1
  linarith

theorem eval_pair_bad
    (hL : L.Fine η) (hM : M.Fine η) (hN : N.Fine η)
    (hf : L.Refines (len C) M f (η ^ 4))
    (hg : L.Refines (len C) N g (η ^ 4))
    (hx : P.Calm x A) (hy : P.Calm y B)
    {good : σ → Prop} {U V loss : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hl : (len C).sb (L.split.part {i | ¬good i}) ≤ loss)
    (hall : ∀ i Y, |pairing (P.book Y (x (f i))) (P.book Y (y (g i)))| ≤ len C Y * (U+V))
    (h : ∀ i Y, good i → |pairing (P.book Y (x (f i))) (P.book Y (y (g i)))| ≤ len C Y * U) :
    |pairing (P.eval M x) (P.eval N y)| ≤ 2001 * evalConst * η * A * B +
      (17*U + loss*V) := by
  classical
  have l17 : len C L.obj ≤ 17 := by linarith [hL.size, (abs_le.mp
    ((L.pack.variation_le_defect _).trans hL.defect_le_one)).2]
  rw [← sub_zero (pairing ..)]
  refine (abs_sub_le ..).trans (add_le_add (P.eval_pair_common hL hM hN hf hg hx hy) ?_)
  rw [sub_zero]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right l17 hU) (mul_le_mul_of_nonneg_right hl hV)))
  rw [L.split.len_eq, show {i | ¬good i} = ↑(Finset.univ.filter fun i => ¬good i) by ext; simp,
    L.split.len_part_finset, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rw [← mul_add]; exact hall i _
  · rename_i hi
    rw [add_zero]
    exact h i _ (not_not.mp hi)

section Grade

variable {Y : C} {α : Type} [Fintype α] [LinearOrder α] (G : Grading X Y α)

def action : Score2 (Sb (P.J X)) → Score2 (Sb (P.J Y)) :=
  (P.exactJ.gradingMap G).rankMono.mapScore2

omit [EvalAPI] in
theorem action_eval [CopyAPI] {L : Layout Y ι}
    (hM : M.Fine η) (hL : L.Fine η) (hc : G.Copies (len C) M L (η ^ 4))
    (hx : P.Calm x A) :
    dist (P.action G (P.eval M x)) (P.eval L x) ≤ evalConst * η * A :=
  CopyAPI.error P G hM hL hc hx fun _ => rfl

omit [EvalAPI] [LengthComplete C] [Finite Ω] [Nonempty Ω] in
theorem action_norm (u) : dist (P.action G u) 0 = dist u 0 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,
    ← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq]
  have h := (P.exactJ.gradingMap G).rankMono.pair_self u.toScore
  rw [Grading.rankMono_scale, one_mul] at h
  exact h

omit [EvalAPI] [LengthComplete C] [Finite Ω] [Nonempty Ω] in
theorem action_pair (u v) : pairing u v ≤ pairing (P.action G u) (P.action G v) := by
  rw [Score2.pairing_eq, Score2.pairing_eq]
  have h := (P.exactJ.gradingMap G).rankMono.pair_le u.l2 v.l2
  rw [Grading.rankMono_scale, one_mul] at h
  exact h

end Grade

section Pad

variable {Ω' : Type} [Finite Ω'] [Nonempty Ω']
variable (P : Panel (Ω × Ω') C D)

omit [EvalAPI] [LengthComplete C] [LengthComplete D] in
theorem amp_left (z) : P.left.amp z = P.amp (z.prod 0) := by
  simp [amp, BookPoint.energy_prod]

theorem eval_left (L : Layout X ι) (x : ι → BookPoint Ω) :
    P.left.eval L x = P.eval L (fun i => (x i).prod 0) := by
  unfold eval
  refine congrArg (fun f => (P.J.relMap L.pack).carry f) ?_
  exact Score2.ext (funext fun t => by
    rw [P.left.evalSpec.mix_ge, P.evalSpec.mix_ge]; simp only [slice_left]; rfl)

end Pad

end OAI.NumberTheory.Langlands.Panel
