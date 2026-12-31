module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VEsplanade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Downstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Midstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza

/-!
Bridge is a course
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

 
namespace Shape
variable {R : Roster} (S : Shape R)
variable {m l : ℕ} [NeZero l]

lemma wing_count (g : m ≤ l) :
    (Fintype.card (S.Air g) : ℤ) = S.overhead l - R.jetDimens m := by
  rw [overhead_eq, ← Fintype.card_congr (S.ventilate g),Fintype.card_sum]
  have h : Fintype.card (R.Dial m) = R.jetDimens m := by
    simp [Roster.Dial, Teich.Index,Roster.jetDimens,jetDim,gaugeDim]
    left; ring
  rw [h]; omega

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

variable [ChartDimAPI R.k] [CourtyardAPI R.k] [ChartChow R.k] [ChartChowAPI R.k]
  [FlatCyclesAPI R.k] [R.Basis] [FlatAPI R.k]

lemma plume_course [NeZero m] (g : m ≤ l) :
    Course (S.plumeOp g) (S.overhead l - R.jetDimens m) := by
  rw [← S.wing_count g]
  exact R.chart_course (S.plume_open g) (S.loftOrigin l ≫ S.liftCrow g)

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
variable [Good (pt R.k)] [AngleLaw R] [OpenSurjAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
variable [S.WindowLaw] [S.Tidy] [TrimOrientLaws R] [S.Boulevard] [ChowModelAPI R.k]

lemma bridge_course (h : S.Fits m l) :
    Course (S.bridgeOp h) (S.overhead l - R.jetDimens m) := by
  have : NeZero m := ⟨by exact_mod_cast h.pos.ne'⟩
  refine Currents.course ?_ (S.perfectQP_trim _) (S.atlas_pqp _)
    (by rw [neg_sub]; exact S.bridgeOp_degree h) (S.bridge_zar h)
  intro y
  obtain ⟨x,hx⟩ := S.overlook_cover _ y
  refine ⟨_,_,_,_,_, overlook_square x h, Boulevard.overlook x m,hx,?_⟩
  rw [overlook_standard]
  exact (S.plume_course h.depth).base _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
