module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-! Payment squares even with fallback meals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Cuisine PIT Supply DG Limits

variable {I : Type} {N : Machine I} [Serre.Available.{0}]
    (U : UFrame I) (L : Lamps N)
    (D : Mint (bowl U L))
    {a b c d : Batch N.N}

abbrev Funded (a : Batch N.N) := (plank U L).ok (glow L a)

abbrev photo (a : Batch N.N) := D.up.obj (meal U L a)

def snap (f : Tape N a b) : photo U L D a ⟶ photo U L D b :=
  D.up.map (mealMap U L f)

variable {U L D}

lemma snap_seq (h : Funded U L b) (f : Tape N a b) (g : Tape N b c) :
    snap U L D (f.seq g) = snap U L D f ≫ snap U L D g := by
  rw [snap, mealMap_seq _ _ h]
  exact D.up.map_comp _ _

open scoped Ac in
lemma dark (n : ¬Funded U L a) : IsZero (photo U L D a) := by
  refine IsZero.iff_id_eq_zero _ |>.mpr ?_
  unfold photo
  rw [← D.up.map_id]
  have e : 𝟙 (meal U L a) = 0 := by
    unfold meal ULPlan.totalObj
    rw [dite_eq_right n]
    exact Mor.aid_zero _
  rw [e, D.up.map_zero]

lemma snap_square {f : Tape N a b} {g : Tape N c d}
    {k : Tape N a c} {l : Tape N b d}
    (ik : IsIso (snap U L D k)) (il : IsIso (snap U L D l)) (eq : k.seq g = f.seq l) :
    snap U L D f ≫ snap U L D l = snap U L D k ≫ snap U L D g := by
  by_cases hb : Funded U L b
  · by_cases hc : Funded U L c
    · rw [← snap_seq hb, ← eq, snap_seq hc]
    · rw [← cancel_epi (inv (snap U L D k))]
      exact (dark hc).eq_of_src _ _
  · rw [← cancel_mono (inv (snap U L D l))]
    exact (dark hb).eq_of_tgt _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
