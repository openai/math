module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrPatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Tile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Wire

/-!
# Correlation naturality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


theorem cut_sup_dist {R : Arith} {A : R.Bundle} (X Y X' Y' : A.Cut) :
    dist (X ⊔ Y) (X' ⊔ Y') ≤ dist X X' + dist Y Y' :=
  le_trans (le_add_of_nonneg_right (rdist_nonneg ..)) (rdist_sup_add_rdist_inf ..)

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)

variable {A A' : B.R.N} {Y : NC A}

/-- Twist a correlation. This identity descends through scalar jets and
the limit independently of the marker shift. -/
theorem Stage.pad_corr (p : Pad (B.R.ofN A) (B.R.ofN A')) (t)
    (h : Member D A Y) :
    (p.extend (B.R.ofN C)).pad (s.corr t A Y) = s.corr t A' (p.pad Y) := by
  let q := p.extend (B.R.ofN C)
  have h' := p.member h
  have aux (ε : ℝ) (he : 0 < ε) :
      dist (q.pad (s.corr t A Y)) (s.corr t A' (p.pad Y))
      ≤ ε * q.rank + ε := by
    rw [← s.strip_all, ← s.strip_all, ← one_mul (ε * q.rank + ε),
      ← vol_all (G := G)]
    apply patch (fun E => dist (q.pad (s.strip t A Y E)) (s.strip t A' (p.pad Y) E)
      ≤ vol E * (ε * q.rank + ε))
    · intro E F e f d he hf
      rw [s.strip_union t h e f d, s.strip_union t h' e f d, q.scales.sup,
        vol_union f d, add_mul]
      exact (cut_sup_dist ..).trans (add_le_add he hf)
    intro k
    refine ⟨_, (near s.cover A Y k he).and (near s.cover A' (p.pad Y) k he), ?_⟩
    intro E e sub
    have d := s.error t h e k (fun u hu => (sub hu).1)
    have d' := s.error t h' e k (fun u hu => (sub hu).2)
    let W := tile A C (turn D A (kLift k) Y) (s.film (tauBack t) E)
    rw [mul_add, ← mul_assoc]
    refine (dist_triangle _ (q.pad W) _).trans (add_le_add ?_ ?_)
    · rw [q.dist_pad]
      exact mul_le_mul_of_nonneg_right d q.nonneg
    · unfold q W
      rw [dist_comm, tile_eq, p.tensor, ← p.turn_pad h, ← tile_eq]
      exact d'
  have hc : Continuous (fun ε : ℝ => ε * q.rank + ε) := by fun_prop
  have le := ge_of_tendsto (hc.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε he => aux ε he)
  apply dist_le_zero.mp
  simpa [q] using le

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
