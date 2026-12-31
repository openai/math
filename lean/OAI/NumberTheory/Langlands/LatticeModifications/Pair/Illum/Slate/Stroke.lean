module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-!
# Convenience lemmas for constructing skates and campaign paths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


namespace Slate

open Cuisine.Tide
variable [Serre.Available.{0}] {n : f.records I}
  {s t : Slate f U m} {s' t' : Slate f U n} {F G : Face} {firm : Prop} {w : Qty}

/-- Belongs to the unary swarm. -/
abbrev Floats (s : Slate f U m) (F : Face) (w : Qty) :=
  Swarm (m.station U F) w s.box

namespace Skates

variable {α : s.Change t}

lemma start (h : Skates F firm w s t α) : s.Floats F w := h.ends.1
lemma stop (h : Skates F firm w s t α) : t.Floats F w := h.ends.2

lemma refl (a : s.Floats F w) : Skates F False w s s (.refl _) := by
  unfold Skates
  rw [meal_refl]
  exact .edge a a ⟨_,mealMap_id ..,False.elim⟩

lemma weaken (h : Skates F firm w s t α) : Skates F False w s t α :=
  Route.change (by
    rintro _ _ a b _ ⟨g, hg, -⟩
    exact .edge a b ⟨g,hg,False.elim⟩) h

lemma edge (g : Tape (f.press m) s.box t.box) (a : s.Floats F w) (b : t.Floats F w)
    (read : f.hum U (x := s.tray) (y := t.tray)
      (fun i => (f.press m).fire i (g.val i)) = α.hom)
    (firmEdge : firm → Hardy (m.station U F) (f.lamp m) g) :
    Skates F firm w s t α := by
  refine Route.edge a b ⟨g, ?_, firmEdge⟩
  change mealMap U (f.lamp m) g = s.solo.inv ≫ₐ α.hom ≫ₐ t.solo.hom
  rw [← read, ← solo_meal, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

lemma pre (r : Carries (f.years I) U F m G n)
    {β : t.Change t'} (a : Skates F firm w s t α) (b : UpTo G False w t t' β) :
    UpTo G False w s t' (α.trans β) := by
  intro e
  have e' := r.collars.climbs (homes_shoal a.stop.toShoal)
  rw [s.meal_trans t]
  convert Route.trans (r.current a e e') (b e') using 1
  simp only [IsoA.trans_assoc]
  let k := climb e'
  erw [← IsoA.trans_assoc k, IsoA.self_trans_symm, IsoA.refl_trans]

end Skates

lemma UpTo.post {α : s.Change s'} {β : s'.Change t'}
    (a : UpTo G firm w s s' α) (b : Skates G firm w s' t' β) :
    UpTo G firm w s t' (α.trans β) := by
  intro e
  rw [s.meal_trans s', ← IsoA.trans_assoc]
  exact Route.trans (a e) b

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
