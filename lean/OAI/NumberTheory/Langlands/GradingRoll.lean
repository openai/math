module

public import OAI.NumberTheory.Langlands.Internal
public import OAI.NumberTheory.Langlands.GradingCross
public import OAI.NumberTheory.Langlands.PiScoreSpace
public import OAI.NumberTheory.Langlands.Weight.WeightHom
public import OAI.NumberTheory.Langlands.RankHomGrid
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
Power arrays at the limit.
An internal family of flags indexed by selections (paths) rolls up into a flag
in a limiting power lattice. Its pairings, squared norms and squared distances
are weighted averages. This also retains control of cuts and their representatives.

Assume `CutRepAPI` for results on rolling; no instances needed just for definitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.Filter

namespace Shares

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (B : Shares) (x y : B → Score2 L)

def pack : Score2 (B.Power L) :=
  Score2.pi (fun j => (Weight.mkRankHom (B.wt j) L).mapScore2 (x j))

theorem ge_pack (t : ℝ) : (B.pack x).ge t = B.vec (fun j => (x j).ge t) := rfl

theorem pairing_pack :
    pairing (B.pack x) (B.pack y) = B.avg (fun j => pairing (x j) (y j)) := by
  simp only [Score2.pairing_eq]
  rw [Score.pair_eq_sum (B.pack x).l2 (B.pack y).l2]
  exact Finset.sum_congr rfl (fun j _ => (Weight.mkRankHom (B.wt j) L).pair_mapScore _ _)


theorem dist_pack_sq : dist (B.pack x) (B.pack y) ^ 2 = B.avg (fun j => dist (x j) (y j) ^ 2) := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_pack, pairing_pack, pairing_pack,
    ← avg_mul, ← avg_add, ← avg_sub]
  congr 1
  funext j
  rw [pairing_self, pairing_self, dist_sq_eq (x j) (y j)]

theorem inRange_pack {a b} (h : ∀ j, (x j).InRange a b) : (B.pack x).InRange a b := by
  rw [Score.inRange_iff_coord]
  exact fun j => (h j).mapScore (Weight.mkRankHom (B.wt j) L)

theorem pack_dilate (a : ℝ) : B.pack (fun j => dilate a (x j)) = dilate a (B.pack x) := by
  simp only [Score2.dilate_eq, pack]
  refine Score2.coord_ext (fun j => ?_)
  rw [Score2.coord_scale, Score2.coord_pi, Score2.coord_pi]
  exact Score2.toScore_injective (RankHom.mapScore_scale ..)

theorem pack_coneAdd : B.pack (fun j => coneAdd (x j) (y j)) = coneAdd (B.pack x) (B.pack y) := by
  simp only [Score2.coneAdd_eq, pack]
  refine Score2.coord_ext (fun j => ?_)
  rw [Score2.coord_add, Score2.coord_pi, Score2.coord_pi, Score2.coord_pi]
  exact Score2.toScore_injective (RankHom.mapScore_add ..)

end Shares

variable {I : Type} {U : UFrame I} (X : CutSeq.{0,0} U) (B : Batch.{0,0} U)

namespace CutSeq

def pack (x : ∀ i, B.shares i → Score2 (X.L i)) : (X.power B).Rows :=
  fun i => (B.shares i).pack (x i)

/-- A flag certified as the roll via all cut representatives. -/
def IsRoll (f : B.Path → X.Flags) (F : (X.power B).Flags) : Prop :=
  ∀ (c : ∀ i, B.shares i → ℝ → X.L i),
    (∀ s, X.Cuts (fun i => c i (s i)) (f s)) →
      (X.power B).Cuts (fun i t => (B.shares i).vec (fun j => c i j t)) F

/-- Pack an internal family into a limiting power. -/
def roll (f : B.Path → X.Flags) : (X.power B).Flags :=
  haveI : Nonempty (X.power B).Flags := ⟨0⟩
  Classical.epsilon (X.IsRoll B f)

variable {X B} {f g : B.Path → X.Flags} {x : ∀ i, B.shares i → Score2 (X.L i)}

theorem isRoll_of_pack (hx : ∀ s, X.Rep (fun i => x i (s i)) (f s))
    {F} (h : (X.power B).Rep (X.pack B x) F) : X.IsRoll B f F := by
  intro c hc
  exact h.cuts.of_sandwich
    (fun hab => X.lim_power_le B (fun s => (hx s).cuts.sandwich (hc s) hab))
    (fun hab => X.lim_power_le B (fun s => (hc s).sandwich (hx s).cuts hab))

private theorem uniform [U.CI] {P : ∀ i, ℕ → B.shares i → Prop}
    (mono : ∀ i, Monotone (P i))
    (h : ∀ s : B.Path, ∃ n, ∀ᶠ i in U.f, P i n (s i)) :
    ∃ n, ∀ᶠ i in U.f, ∀ j, P i n j := by
  by_contra hn
  rw [not_exists] at hn
  have bad (n : ℕ) : ∀ᶠ i in U.f, ∃ j, ∀ k < n, ¬ P i k j := by
    have hh : ∀ᶠ i in U.f, ¬ ∀ j, P i n j := Ultrafilter.compl_mem_iff_notMem.mpr (hn n)
    filter_upwards [hh] with i hi
    obtain ⟨j, hj⟩ := not_forall.mp hi
    exact ⟨j, fun k hk hp => hj (mono i hk.le j hp)⟩
  obtain ⟨s, hs⟩ := U.saturation_nat bad
  obtain ⟨n, hh⟩ := h s
  obtain ⟨_, h₁, h₂⟩ := (hh.and (hs n)).exists
  exact h₂ h₁

variable [U.CI] [CutRepAPI]

private theorem exists_pack (hx : ∀ s, X.Rep (fun i => x i (s i)) (f s)) :
    ∃ F, (X.power B).Rep (X.pack B x) F := by
  apply (CutRepAPI.exists_iff ..).mpr
  intro ε he
  let P i (n : ℕ) j := ∃ y : Score2 (X.L i), y.InRange (-n) n ∧ dist (x i j) y < ε/2
  have mono (i) : Monotone (P i) := by
    have cm : Monotone (Score.constant (L := X.L i)) := by
      intro a b h t
      rw [Score.ge_constant, Score.ge_constant]
      split
      · rename_i ht; rw [ite_eq_left (ht.trans h)]
      · exact bot_le
    intro a b h j
    rintro ⟨y, ⟨hl, hu⟩, hd⟩
    have hab : (a : ℝ) ≤ b := Nat.cast_le.mpr h
    exact ⟨y, ⟨(cm (neg_le_neg hab)).trans hl, hu.trans (cm hab)⟩, hd⟩
  obtain ⟨n, hn⟩ := uniform mono (fun s =>
    (CutRepAPI.exists_iff ..).mp ⟨_, hx s⟩ _ (half_pos he))
  refine ⟨n, ?_⟩
  filter_upwards [hn, B.tendsto_total.eventually (ge_mem_nhds one_lt_two)] with i hi ht
  choose y hy hd using hi
  refine ⟨(B.shares i).pack y, (B.shares i).inRange_pack _ hy, ?_⟩
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  rw [pack, Shares.dist_pack_sq]
  refine lt_of_le_of_lt ((B.shares i).avg_mono (fun j =>
    pow_le_pow_left₀ dist_nonneg (hd j).le 2)) ?_
  rw [Shares.avg_const]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) ?_
  nlinarith


variable (X B)

theorem roll_cuts (hf : X.Internal f) : X.IsRoll B f (X.roll B f) := by
  obtain ⟨_, hx⟩ := hf
  obtain ⟨_, h⟩ := exists_pack hx
  exact Classical.epsilon_spec ⟨_, isRoll_of_pack hx h⟩

theorem roll_rep (hx : ∀ s, X.Rep (fun i => x i (s i)) (f s)) :
    (X.power B).Rep (X.pack B x) (X.roll B f) := by
  obtain ⟨_, h⟩ := exists_pack hx
  have hc := X.roll_cuts B ⟨x,hx⟩ (fun i j => (x i j).ge) (fun s => (hx s).cuts)
  exact (h.cuts.unique hc) ▸ h

theorem roll_const (F : X.Flags) : X.roll B (fun _ => F) = X.repeatFlag B F := by
  obtain ⟨x, hx⟩ := CutRepAPI.surj X F
  exact (X.roll_cuts B (.const F) (fun i _ => (x i).ge) (fun _ => hx.cuts)).unique
    (hx.cuts.map (X.diagMap B))

theorem roll_zero : X.roll B (fun _ => 0) = 0 := by rw [roll_const, repeatFlag_zero]

theorem pairing_roll (hf : X.Internal f) (hg : X.Internal g) :
    pairing (X.roll B f) (X.roll B g) = B.mean (fun s => pairing (f s) (g s)) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  refine tendsto_nhds_unique ((X.roll_rep B hx).tendsto_pairing (X.roll_rep B hy)) ?_
  exact (B.tendsto_mean (x := fun i j => pairing (x i j) (y i j))
    (fun s => (hx s).tendsto_pairing (hy s))).congr
      (fun i => ((B.shares i).pairing_pack (x i) (y i)).symm)


theorem radius_roll (hf : X.Internal f) :
    dist (X.roll B f) 0 ^ 2 = B.mean (fun s => dist (f s) 0 ^ 2) := by
  simpa only [pairing_self] using X.pairing_roll B hf hf

theorem dist_roll_sq (hf : X.Internal f) (hg : X.Internal g) :
    dist (X.roll B f) (X.roll B g) ^ 2 = B.mean (fun s => dist (f s) (g s) ^ 2) := by
  rw [dist_sq_eq, X.radius_roll B hf, X.radius_roll B hg, X.pairing_roll B hf hg,
    ← Batch.mean_mul, ← Batch.mean_add, ← Batch.mean_sub]
  exact congrArg _ (funext (fun _ => (dist_sq_eq ..).symm))

theorem dist_roll_le (hf : X.Internal f) (hg : X.Internal g) {c : ℝ}
    (h : ∀ s, dist (f s) (g s) ≤ c) :
    dist (X.roll B f) (X.roll B g) ≤ c := by
  apply (sq_le_sq₀ dist_nonneg (dist_nonneg.trans (h (Classical.ofNonempty)))).mp
  rw [X.dist_roll_sq B hf hg]
  exact B.mean_le ((hf.dist hg).pow _) (fun s => pow_le_pow_left₀ dist_nonneg (h s) _)

theorem roll_dilate (hf : X.Internal f) (a : ℝ) :
    X.roll B (fun s => dilate a (f s)) = dilate a (X.roll B f) := by
  obtain ⟨x, hx⟩ := hf
  have ht : Tendsto (fun _ : I => a) U.f (nhds a) := tendsto_const_nhds
  have h := X.roll_rep B (x := fun i j => dilate a (x i j))
    (fun s => CutRepAPI.dilate (hx s) ht)
  have he : X.pack B (fun i j => dilate a (x i j)) = fun i => dilate a (X.pack B x i) :=
    funext fun i => (B.shares i).pack_dilate (x i) a
  rw [he] at h
  exact h.unique (CutRepAPI.dilate (X.roll_rep B hx) ht)

theorem roll_coneAdd (hf : X.Internal f) (hg : X.Internal g) :
    X.roll B (fun s => coneAdd (f s) (g s)) = coneAdd (X.roll B f) (X.roll B g) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  have h := X.roll_rep B (x := fun i j => coneAdd (x i j) (y i j))
    (fun s => CutRepAPI.coneAdd (hx s) (hy s))
  have he : X.pack B (fun i j => coneAdd (x i j) (y i j)) =
      fun i => coneAdd (X.pack B x i) (X.pack B y i) :=
    funext fun i => (B.shares i).pack_coneAdd (x i) (y i)
  rw [he] at h
  exact h.unique (CutRepAPI.coneAdd (X.roll_rep B hx) (X.roll_rep B hy))

theorem Map.flag_roll {X Y : CutSeq.{0,0} U} {f : B.Path → X.Flags}
    (k : X.Map Y) (hf : X.Internal f) :
    (k.power B).flag (X.roll B f) = Y.roll B (fun s => k.flag (f s)) := by
  obtain ⟨x, hx⟩ := hf
  have hf : X.Internal f := ⟨x, hx⟩
  exact ((X.roll_rep B hx).cuts.map (k.power B)).unique
    (Y.roll_cuts B (hf.map k) (fun i j t => k.micro i ((x i j).ge t))
      (fun s => (hx s).cuts.map k))


/-- Nested family criterion; rows present jointly across both selections. -/
theorem internal_roll_of_rep {M : I → Type*} {g : (∀ i, M i) → B.Path → X.Flags}
    {x : ∀ i, M i → B.shares i → Score2 (X.L i)}
    (hx : ∀ t s, X.Rep (fun i => x i (t i) (s i)) (g t s)) :
    (X.power B).Internal (fun t => X.roll B (g t)) :=
  ⟨fun i m => (B.shares i).pack (x i m),
    fun t => X.roll_rep B (x := fun i => x i (t i)) (hx t)⟩

theorem internal_roll {M : I → Type*} {g : (∀ i, M i) → B.Path → X.Flags}
    (h : X.Internal (fun s : ∀ i, M i × B.shares i =>
      g (fun i => (s i).1) (fun i => (s i).2))) :
    (X.power B).Internal (fun t => X.roll B (g t)) :=
  h.elim fun x hx => X.internal_roll_of_rep B (x := fun i m j => x i (m,j))
    (fun t s => hx (fun i => (t i,s i)))

end CutSeq


namespace GradeSeq

variable {B} [U.CI] [CutRepAPI]
  {X Y : GradeSeq.{0,0} U} {H : X.Hom Y} (P : Patch H B)
  {w v u : I → PosReal} {D : WidthDiv U w v}

theorem Patch.grades_roll
    (hw : P.Full w) (hv : P.Full v)
    {f : B.Path → (X.win w).Flags} {g : B.Path → (X.win v).Flags}
    (hf : (X.win w).Internal f) (hg : (X.win v).Internal g)
    (h : ∀ s, X.Grades D (f s) (g s)) :
    Y.Grades D (P.assembleFlag w ((X.win w).roll B f)) (P.assembleFlag v ((X.win v).roll B g)) := by
  refine P.grades_assembleFlag D hw hv ?_
  rw [CutSeq.Map.flag_roll _ _ hf, CutSeq.Map.flag_roll _ _ hg]
  exact congrArg _ (funext (fun s => (h s).eq))

variable {f : B.Path → (X.win v).Flags}

theorem internal_test (D : WidthDiv U w v) (hf : (X.win v).Internal f) (z : (X.win w).Flags) :
    U.RealInternal (fun s => X.test D z (f s)) :=
  (CutSeq.Internal.const (X.grade D z)).pairing (hf.map ((X.win v).diagMap D.batch))

variable (E : WidthDiv U v u) (K : WidthDiv U w u)

include E in
theorem mean_test_le (R : CutSeq.Map ((X.win v).power B) (X.win u))
    (hd : D.Long) (hR : X.BelowFirst R)
    (hf : (X.win v).Internal f) (z : (X.win w).Flags) :
    B.mean (fun s => X.test D z (f s)) ≤ X.test K z (R.flag ((X.win v).roll B f)) := by
  refine le_trans ?_ (X.test_cross E K R hd hR z ((X.win v).roll B f))
  rw [CutSeq.Map.flag_roll _ _ hf, ← CutSeq.roll_const,
    CutSeq.pairing_roll _ _ (.const _) (hf.map _)]
  exact le_rfl

include E in
/-- Crossing lower tests through a flow. -/
theorem Flow.le_test (F : X.Flow v u B) (hd : D.Long)
    (hf : (X.win v).Internal f) {z : (X.win w).Flags}
    {a : ℝ} (h : ∀ s, a ≤ X.test D z (f s)) :
    a ≤ X.test K z (F.flag ((X.win v).roll B f)) :=
  (B.le_mean (internal_test D hf z) h).trans (mean_test_le E K _ hd F.belowFirst hf z)

end OAI.NumberTheory.Langlands.GradeSeq
