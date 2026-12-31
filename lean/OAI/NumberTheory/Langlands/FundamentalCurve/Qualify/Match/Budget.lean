module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Pair

/-!
# Loss budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


/-- The penalty for replacing a common bound by a local bound. -/
theorem bill {α : Type*} [Lattice α] [Ranked α]
    (S W Z Z' X T : α) (h : Z ≤ Z') (e : W ⊓ Z' = (W ⊓ Z) ⊔ T) :
    gap (S ⊓ Z') (X ⊔ Z) ≤
      gap (S ⊓ Z') W - gap (S ⊓ Z) W + gap T X := by
  let B := W ⊓ Z'
  have eq (Y) (y : Y ≤ Z') : gap Y W = gap Y B := by
    rw [show B = W ⊓ Z' from rfl, gap, gap, ← inf_assoc,
      inf_eq_left.mpr (show _ ≤ Z' from le_trans inf_le_left y)]
  rw [eq _ inf_le_right, eq _ (inf_le_right.trans h)]
  apply le_trans (gap_triangle _ (S ⊓ Z ⊔ B) _)
  apply add_le_add
  · rw [gap_eq, ← sup_assoc, sup_eq_left.mpr (inf_le_inf_left _ h), gap_eq, gap_eq]
    linarith
  · have l : S ⊓ Z ⊔ B ≤ T ⊔ Z :=
      sup_le (inf_le_right.trans le_sup_right)
        (e.trans_le (sup_le (inf_le_right.trans le_sup_right) le_sup_left))
    have a := gap_sup_add_gap_inf T Z X Z
    rw [gap_self] at a
    exact (gap_mono_left l _).trans (by linarith [gap_nonneg (T ⊓ Z) (X ⊓ Z)])

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {γ : ReturnGerm B.P} {C : B.R.N}
variable (p : Pair D γ) (s : Stage B D C)

variable [GermExactAPI]

theorem strip (c : Chart D γ) (b) (q : Probe B D) (E : Set G) :
    c.atWin b (q.A ⊗ₒ C) (s.strip 0 q.A q.Y E) =
      c.atWin b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y) ⊓
        γ.right (B.R.ofN q.A) (B.R.ofN C) b (c.atWin b C (s.film (tauBack 0) E)) := by
  rw [Stage.strip, c.inf _ (s.mem_corr _ q.mem) ((s.film_mem _ E).wr_mem q.A),
    c.lcyl _ (s.film_mem _ E)]

omit [GermExactAPI] in
theorem strip_mem (q : Probe B D) (E : Set G) :
    Member D _ (s.strip 0 q.A q.Y E) :=
  (s.mem_corr _ q.mem).inf ((s.film_mem _ E).wr_mem _)

def margin (c : Chart D γ) (b : ℝ) (q : Probe B D) (E : Set G) (k : G) :=
  c.atWin b (q.A ⊗ₒ C) (tile q.A C (q.face k) (s.film (tauBack 0) E))

def Tight (q : Probe B D) (E : Set G) (k : G) (δ : ℝ) : Prop :=
  ∀ u ∈ E, dist (q.face u) (q.face k) ≤ δ

theorem estimate (c : Chart D γ) {b} (hb : 0 < b) (q : Probe B D)
    {E : Set G} (he : MeasurableSet E) {k : G} {δ} (h : Tight q E k δ) :
    dist (c.atWin b _ (s.strip 0 q.A q.Y E)) (margin s c b q E k) ≤
      b * (vol E * δ) := by
  rw [margin, c.metric _ (strip_mem s q _) ((q.face_mem _).tile_mem (s.film_mem _ _)),
    max_eq_left hb.le]
  exact mul_le_mul_of_nonneg_left (s.error _ q.mem he k h) hb.le

theorem total {I : Set G} (hi : MeasurableSet I) (q : Probe B D)
    {δ} (h : Tight q I 1 δ) :
    potential p s I q univ ≤ p.b * (vol I * δ) + fee p s q := by
  refine (gap_mono_left inf_le_left _).trans ((gap_triangle (spot p s I q) _ _).trans
    (add_le_add_left ?_ (fee p s q)))
  apply le_trans (gap_anti_right
    (show p.l.atWin _ _ (s.strip 0 q.A q.Y I) ≤ _ from
      (strip s p.l p.b q I).trans_le inf_le_left) _)
  have e := estimate s p.l p.wide q hi h
  rw [dist_comm, margin, q.face_one] at e
  exact (gap_le_rdist ..).trans e

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
