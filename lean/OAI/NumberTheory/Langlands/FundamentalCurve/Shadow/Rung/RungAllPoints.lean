module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungFar
import OAI.Topology.Langlands.Separate

/-!
# Compact and far point laws together
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open Topology.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}


omit [SecondCountableTopology T.K] in
private theorem pt (p : L.Pt) :
    (∃ x : L.CompactPt, x.pt = p) ∨ ¬ IsCompact (MulAction.orbit L.Z p) :=
  (em _).imp_left (fun h => ⟨⟨p,h⟩,rfl⟩)

variable {L} [Stations L] [Spot B.R]

theorem depth_wr (hf : (s L).rat f) (hz : 0 < room L Z) (p : L.Pt) :
    (s L).depth p (f ▷ₐ Z) = (s L).depth p f := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_depth,here_depth]
    exact x.eval.spot.depth_wr (ambient hf) ((space L Z) ▸ hz)
  · exact Far.whisker hp hf hz

theorem depth_tensor {V} {g : Mor Z V} (hf : (s L).rat f) (hg : (s L).rat g)
    {p : L.Pt} (h : (s L).depth p f ≠ ⊥) (k : (s L).depth p g ≠ ⊥) :
    (s L).depth p (f ⊗ₐ g) = (s L).depth p f + (s L).depth p g := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_depth] at h k
    rw [here_depth,here_depth,here_depth]
    exact x.eval.spot.depth_tensor h k
  · exact Far.tensor_pair hp hf hg h k


omit [Stations L] in
private theorem here_strict (x : L.CompactPt) (hf : (s L).StrictAt x.pt f) :
    x.eval.Strict (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) :=
  x.eval.spot.strict_iff.mpr (by rw [← here_depth]; exact hf.ok)


theorem q_wr {p : L.Pt} (hf : (s L).StrictAt p f) (t) (Z : B.R.NG) :
    (s L).q p t (f ▷ₐ Z) = (s L).q p t f * room L Z := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_q,here_q,space]
    exact x.eval.spot.q_wr (here_strict x hf) _ _
  · rw [Far.flat L hp (rat_wr' hf.rat Z),Far.flat L hp hf.rat t]
    exact (wr_point p hf.rat Z).2


theorem q_tensor {p : L.Pt} {V} {g : Mor Z V} (hf : (s L).StrictAt p f)
    (hg : (s L).StrictAt p g) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (s L).q p t f * (s L).q p u g ≤ (s L).q p (t+u) (f ⊗ₐ g) := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_q,here_q,here_q]
    exact x.eval.spot.q_tensor (here_strict x hf) (here_strict x hg) ht hu
  · rw [Far.flat L hp hf.rat,Far.flat L hp hg.rat,
      Far.flat L hp (rat_tensor hf.rat hg.rat)]
    exact (product_point hf hg).2.ge


omit [Stations L] in
theorem q_mono (p : L.Pt) (hf : (s L).rat f) : Monotone (fun t => (s L).q p t f) := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · simp only [here_q]
    exact x.eval.spot.q_mono ..
  · intro t u h
    dsimp only
    rw [Far.flat L hp hf t,Far.flat L hp hf u]

omit [Spot B.R] in
theorem continuous_q0 (hf : (s L).rat f) : Continuous (fun p => (s L).q p 0 f) := by
  obtain ⟨u,h,rfl⟩ := hf
  simp only [obs_zero L _ h]
  exact (Point.continuous_obsRank ..).comp WireSys.SubRightAct.Pt.continuous_toPoint

theorem continuous_q [L.CompactLaws] (hf : (s L).rat f) :
    Continuous (fun p : L.CompactPt × ℝ => (s L).q p.1.pt p.2 f) := by
  refine continuous_prod_real_mono (fun x : L.CompactPt => fun t => (s L).q x.pt t f)
    (fun t => ?_) (fun x => ?_) (fun x => q_mono _ hf)
  · obtain ⟨u,h,rfl⟩ := hf
    simp only [obs_q L _ h, Bundle.obsRank]
    exact (Dial.speed_continuous_compact ..).sub (Dial.speed_continuous_compact ..)
  · simp only [here_q]
    exact x.eval.spot.q_continuous ..


variable [Dial.Normal L]

theorem depth_neg (p : L.Pt) (hf : (s L).rat f) :
    (s L).depth p (-f) = (s L).depth p f := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_depth,here_depth]
    exact x.eval.spot.depth_neg _ _ (B.R.ng.map f)
  · exact Far.neg hp hf

theorem depth_add (p : L.Pt) {g : Mor X Y} (hf : (s L).rat f) (hg : (s L).rat g) :
    min ((s L).depth p f) ((s L).depth p g) ≤ (s L).depth p (f+g) := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_depth,here_depth,here_depth]
    exact x.eval.spot.depth_add ..
  · exact Far.add hp hf hg

theorem depth_seq (p : L.Pt) {g : Mor Y Z} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).depth p f + (s L).depth p g ≤ (s L).depth p (f ≫ₐ g) := by
  rcases pt L p with ⟨⟨x,rfl⟩⟩|hp
  · rw [here_depth,here_depth,here_depth]
    exact x.eval.spot.depth_seq ..
  · exact Far.seq hp hf hg

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
