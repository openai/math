module

public import OAI.NumberTheory.Langlands.RepeatBasic
public import OAI.NumberTheory.Langlands.ConvexSet
import OAI.NumberTheory.Langlands.CAT0Projection

/-!
# Projecting to repetitions

Bounds on transposition displacement along a segment. Replaces
signed-permutation barycenter by closest fixed point.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open Langlands

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [QLinear C] [RepDescent.{u}]
  {S : LMS C} {A : Row C} {I : Type} [Finite I] [Nonempty I]

open Set

/-- A repetition belongs to any closed convex set of scalar-bounded points
containing the gate orbit. -/
theorem exists_rep_mem {x : S (A.reps I)} {s : Set (S (A.reps I))}
    (hcl : IsClosed s) (hcx : GeoConvex s)
    (hb : ∀ z ∈ s, IsScalarBound 0 z) (hx : ∀ g : MatIso I I, S.gate g x ∈ s) :
    ∃ y : S A, S.rep I y ∈ s := by
  let t := ⋂ g : MatIso I I, S.gate g ⁻¹' s
  have tc : IsClosed t := isClosed_iInter fun g ↦
    hcl.preimage (S.isometry_gate g).continuous
  have tx : GeoConvex t := geoConvex_iInter fun g ↦
    hcx.preimage (fun _ _ _ _ _ ↦ (S.isometry_gate g).interp ..)
  let z := geoProj t 0
  have hz : IsGeoProj t 0 z := tx.isGeoProj tc.isComplete ⟨x, mem_iInter.mpr hx⟩ 0
  have hm : ∀ g : MatIso I I, S.gate g z ∈ s := mem_iInter.mp hz.mem
  have hfix (g : MatIso I I) : S.gate g z = z := by
    apply hz.fixed
    · apply mem_iInter.mpr
      intro f
      change S.gate f (S.gate g z) ∈ s
      exact (S.gate_trans g f z) ▸ hm (g.trans f)
    · simpa using (S.dist_gate g 0 z).le
  have zs : z ∈ s := by simpa using hm (.refl I)
  obtain ⟨y,hy⟩ := RepDescent.fixed (hb z zs) hfix
  exact ⟨y, hy.symm ▸ zs⟩

/-- Given a closed convex set containing the orbit of x, one can find a y
whose repetition lies in that set, such that the transposition displacement
at x is controlled along the segment. -/
theorem switch_from_rep {x : S (A.reps I)} {s : Set (S (A.reps I))}
    (hcl : IsClosed s) (hcx : GeoConvex s)
    (hb : ∀ z ∈ s, IsScalarBound 0 z) (hx : ∀ g : MatIso I I, S.gate g x ∈ s) :
    ∃ y : S A, S.rep I y ∈ s ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        t * S.switchMove x ≤ 4 * S.switchMove (interp (S.rep I y) x t) := by
  let r := s ∩ range (S.rep I (A := A))
  have rc : IsClosed r := hcl.inter (S.isometry_rep I).isClosedEmbedding.isClosed_range
  have rg : GeoConvex r := hcx.inter (S.isometry_rep I).geoConvex_range
  have rn : r.Nonempty := by
    obtain ⟨y,hy⟩ := exists_rep_mem hcl hcx hb hx
    exact ⟨_, hy, mem_range_self y⟩
  obtain ⟨y,hy⟩ : ∃ y : S A, IsGeoProj r x (S.rep I y) := by
    have h := rg.isGeoProj rc.isComplete rn x
    obtain ⟨y,e⟩ := h.mem.2
    exact ⟨y, e.symm ▸ h⟩
  refine ⟨y, hy.mem.1, fun t ht ↦ ?_⟩
  let w := interp (S.rep I y) x t
  let b := Metric.closedBall w (2 * S.switchMove w)
  have horb (g : MatIso I I) : S.gate g w ∈ s ∩ b := by
    constructor
    · unfold w
      rw [(S.isometry_gate g).interp, gate_rep]
      exact hcx.interp_mem hy.mem.1 (hx _) _
    · exact Metric.mem_closedBall.mpr (by rw [dist_comm]; exact S.dist_gate_le ..)
  obtain ⟨z,zm,zb⟩ := exists_rep_mem (hcl.inter Metric.isClosed_closedBall)
    (hcx.inter (geoConvex_closedBall ..)) (fun _ h ↦ hb _ h.1) horb
  have hzw := Metric.mem_closedBall.mp zb
  have hd := hy.min (show S.rep I z ∈ r from ⟨zm, mem_range_self z⟩)
  have htw : dist w x = (1 - t) * dist x (S.rep I y) := by
    rw [dist_comm x]; exact dist_interp_right _ _ ht.1 ht.2
  have htri := dist_triangle (S.rep I z) w x
  rw [dist_comm (S.rep I z) x, htw] at htri
  linarith [mul_le_mul_of_nonneg_left (S.switchMove_le x y) ht.1]

end OAI.NumberTheory.Langlands.LMS
