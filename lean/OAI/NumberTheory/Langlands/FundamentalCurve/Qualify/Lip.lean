module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Natural

/-!
# Correlation is non-expanding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


theorem dist_inf_eq {R : Arith} {A : R.Bundle} (X Y : A.Cut) :
    dist X Y = rk X + rk Y - 2 * rk (X ⊓ Y) := by
  change rdist X Y = _
  rw [rdist_eq]
  linarith [Ranked.rk_sup_add_rk_inf X Y]

theorem dist_tile {R : Arith} [R.NeutralTensor] (A C : R.N) (X Y : NC A) (Z : NC C) :
    dist (tile A C X Z) (tile A C Y Z) = rk Z * dist X Y := by
  have h : tile A C X Z ⊓ tile A C Y Z = tile A C (X ⊓ Y) Z := by
    unfold tile
    rw [(wl_scales A C).inf]
    rw [inf_inf_inf_comm, inf_idem]
  rw [dist_inf_eq, dist_inf_eq, h, tile_rank, tile_rank, tile_rank]
  ring

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)

theorem Stage.lip (t) {A : B.R.N} {X Y : NC A} (h : Member D A X)
    (h' : Member D A Y) :
    dist (s.corr t A X) (s.corr t A Y) ≤ dist X Y := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  rw [← s.strip_all, ← s.strip_all, ← one_mul (_ + ε), ← vol_all (G := G)]
  apply patch (fun E => dist (s.strip t A X E) (s.strip t A Y E) ≤ vol E * (dist X Y + ε))
  · intro E F e f d he hf
    rw [s.strip_union t h e f d, s.strip_union t h' e f d,
      vol_union f d, add_mul]
    exact (cut_sup_dist ..).trans (add_le_add he hf)
  intro k
  refine ⟨_, (near s.cover A X k (half_pos he)).and
    (near s.cover A Y k (half_pos he)), ?_⟩
  intro E e sub
  have d := s.error t h e k (fun u hu => (sub hu).1)
  have d' := s.error t h' e k (fun u hu => (sub hu).2)
  rw [dist_comm] at d'
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add_left d _) d').trans ?_)
  rw [dist_tile, s.film_size _ e, h.dist_eq h']
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
