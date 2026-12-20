/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.RackMatrix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
  (V : (C.views g).Obj)
  (n : ℕˢ) [G.Small (HFin n)] [g.Small (HFin n)]

/-- Lower-triangular Toeplitz (from i to j at offset j-i). -/
def toe (f : ℕˢ → V.Edge) : (V.rack (HFin n)).Edge :=
  V.blocks (fun i j => if hval i ≤ hval j then f (hval j - hval i) else 0)

/-- One offset. -/
def hop (a : V.Edge) (d : ℕˢ) : (V.rack (HFin n)).Edge :=
  V.blocks (fun i j => if hval i + d = hval j then a else 0)

@[legal] theorem legal_toe : Legal (@toe G g κ C) := by unfold toe; legal
@[legal] theorem legal_hop : Legal (@hop G g κ C) := by unfold hop; legal

variable (f : ℕˢ → V.Edge) (a : V.Edge) (d : ℕˢ)
variable {n}

theorem tile_toe (i j : HFin n) (l : Legal f := by legal) :
    V.tile (V.toe n f) i j = if hval i ≤ hval j then f (hval j - hval i) else 0 :=
  V.tile_blocks i j

theorem tile_hop (i j : HFin n) :
    V.tile (V.hop n a d) i j = if hval i + d = hval j then a else 0 :=
  V.tile_blocks i j

theorem tile_hop_toe (i j : HFin n) (l : Legal f := by legal) :
    V.tile ((V.hop n a d).comp (V.toe n f)) i j =
      if hval i + d ≤ hval j then a.comp (f (hval j - hval i - d)) else 0 := by
  rw [tile_comp]
  split
  · rename_i h
    obtain ⟨k,e⟩ : ∃ k : HFin n, hval k + d = hval j := by
      standardize with h
      exact ⟨⟨j.val - d,by omega⟩, by dsimp; omega⟩
    rw [Hom.sum_eq_single k]
    · rw [tile_hop, tile_toe (l := l), ite_eq_left e, ite_eq_left (by standardize with e h; omega),
        show hval k - hval i = hval j - hval i - d by standardize with e; omega]
    intro r hr; rw [tile_hop, ite_eq_right (by standardize with e hr; omega), Hom.zero_comp]
  · rename_i h
    refine Eq.trans (Hom.sum_congr (fun k => ?_)) Hom.sum_zero
    rw [tile_hop, tile_toe (l := l)]; split
    · rename_i e; rw [ite_eq_right (by standardize with h e; omega), Hom.comp_zero]
    exact Hom.zero_comp _

theorem tile_toe_hop (i j : HFin n) (l : Legal f := by legal) :
    V.tile ((V.toe n f).comp (V.hop n a d)) i j =
      if hval i + d ≤ hval j then (f (hval j - hval i - d)).comp a else 0 := by
  rw [tile_comp]
  split
  · rename_i h
    obtain ⟨k,e⟩ : ∃ k : HFin n, hval i + d = hval k := by
      standardize with h
      exact ⟨⟨_, by exact lt_of_le_of_lt h j.isLt⟩,rfl⟩
    rw [Hom.sum_eq_single k]
    · rw [tile_hop, ite_eq_left e, tile_toe (l := l), ite_eq_left (by standardize with e h; omega),
        show hval j - hval k = hval j - hval i - d by standardize with e; omega]
    intro r hr; rw [tile_hop, ite_eq_right (by standardize with e hr; omega), Hom.comp_zero]
  · rename_i h
    refine Eq.trans (Hom.sum_congr (fun k => ?_)) Hom.sum_zero
    rw [tile_hop]; split
    · rename_i e; rw [tile_toe (l := l), ite_eq_right (by standardize with h e; omega), Hom.zero_comp]
    exact Hom.comp_zero _

variable (n)

theorem hop_comm (h : ∀ k, a.comp (f k) = (f k).comp a) (l : Legal f := by legal) :
    (V.hop n a d).comp (V.toe n f) = (V.toe n f).comp (V.hop n a d) := by
  apply V.tile_ext; intro i j
  rw [tile_hop_toe (l := l), tile_toe_hop (l := l), h]

end OAI.NumberTheory.RankCircuits.Arena.Obj
