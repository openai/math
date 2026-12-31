module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Cost by wire-system rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

def weight (T : WireSys N) : Cost N where
  rank := T.mass
  cost f := rk (T.map f ⊤)

theorem cost_formula (T : WireSys N) (f : Mor X Y) :
    (weight T).cost f = T.mass X - rk (T.pre f ⊥) := by
  have h := T.rk_map_eq_sub f ⊤
  rw [top_inf_eq] at h
  exact h

theorem detects (ht : (weight T).Strict) {f : Mor X Y} (h : T.map f ⊤ ≤ ⊥) : f = 0 := by
  apply ht.detects
  change rk (T.map f ⊤) = 0
  rw [bot_unique h]
  exact T.rk_bot

theorem detects_seq (ht : (weight T).Strict) {f : Mor X Y} {g : Mor Y Z}
    (h : T.map f ⊤ ≤ T.pre g ⊥) : f ≫ₐ g = 0 := by
  apply detects ht
  rw [T.map_seq, T.map_le_iff]
  exact h


/-- Precomposing by a section-projection fixes f if f has a large enough kernel. -/
theorem fix_left (ht : (weight T).Strict) {d : Mor X Y} {u : Mor Y X}
    (hd : u ≫ₐ d = aid _) {f : Mor X Z} (h : T.pre d ⊥ ≤ T.pre f ⊥) :
    (d ≫ₐ u) ≫ₐ f = f := by
  have w : T.map (d ≫ₐ u - aid X) ⊤ ≤ T.pre d ⊥ := by
    rw [← T.map_le_iff, ← T.map_seq, Mor.sub_seq, Mor.seq_assoc, hd]
    simp
  have k := detects_seq ht (w.trans h)
  rwa [Mor.sub_seq, Mor.aid_seq, sub_eq_zero] at k

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
