module

import OAI.NumberTheory.Langlands.AG.DimensionBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Lather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Shoot
import OAI.NumberTheory.Langlands.AG.Pure

/-!
# Dimensions of roots and Delta
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG Space Job

variable {G : Ground}

variable [ChartDimAPI G.k]

private lemma root_iff {X : Job G} (c : X.Clean) {n} (p : PureDim X.space (n+1))
    (x : X.space.Pt) :
    X.param.RootPoint x ↔ x ∉ X.nz ∧ dimCl x = n := by
  rw [nz,Set.mem_compl_iff,not_not]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    have d := c.dense
    rw [nz, QC.Sec.zeroSet_eq, compl_compl] at d
    rw [Parameter.RootPoint, QC.Sec.zeroSet_eq] at h
    have eq := c.charted.cut_dim (L := QC.Line.one _) d p h
    rw [Nat.cast_add,Nat.cast_one] at eq
    exact ENat.add_left_injective_of_ne_top (by simp) eq
  · rintro ⟨hx,e⟩
    refine ⟨hx,?_⟩
    intro y hy l
    by_contra h
    have v := dimCl_add_one_le (lt_of_le_not_ge l h)
    have m : IsMin y := by
      intro z l'
      by_contra h'
      have r := dimCl_add_one_le (lt_of_le_not_ge l' h')
      have := c.charted.quasiSober
      have s := ((add_le_add_left v _).trans r).trans (p.dimCl_le z)
      rw [e] at s
      exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self (n+1)) s
    exact min_mem c.charted X.open_nz c.dense m hy

lemma proveDeltaAPI [AmpleAPI] (w : Wash G) : DeltaAPI G where
  pull y x x' _ a := pond_pull x x' y a w
  unique y _ u _ a _ _ s t := (modest_grip y).unique (thin u) a s t
  integral p x x' y y' a := pond_integral x x' y' a p y w
  ample p x x' y y' a _ := pond_ample x x' y' a p y w
  noble y x := cut_noble x y
  pure_dim y x _ := noble_pure y x
  dim_root x _ p := root_iff x p
  rooted x _ o e _ := root_map x.charted o e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
