module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Gallery.Star
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Embroidery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House

/-!
# Pair and sector recipe
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

namespace Arc
variable (D)

abbrev Mat (s : Shape) := Panel D.P s

abbrev pattern (p : Matching w) : Rule (D.Mat w.shape) (D.purse w) :=
  D.embroider p (.refl _)

lemma formula_pattern (p : Matching w) : D.Formula (D.pattern p) :=
  (D.anchored_embroider p _).formula

variable {ι : Type}

def flag (r : Roster w E ι) (i : ι) :=
  (D.pattern (r.mat i)).amplify (r.enter i).range

lemma anchored_flag (r : Roster w E ι) (i) : D.Anchored (D.flag r i) :=
  .amplify (D.anchored_embroider ..) _

lemma formula_flag (r : Roster w E ι) (i) : D.Formula (D.flag r i) :=
  (D.anchored_flag ..).formula

end Arc

namespace House

variable (H : House g V C)

def shuttle (p : Matching w) := (H.wall w).view (g.star w) (D.pattern p)

def pair : H.Pair := fun x y => H.shuttle (.pair x y)

abbrev theater := H.stage H.pair

namespace Built
variable [TensorMeasured C] {H} (b : H.Built)
include b

lemma shuttle_join (p : Matching w) (q : Matching w') :
    H.shuttle (p.join q) = (H.shuttle p).tensor (H.shuttle q) := by
  unfold shuttle
  rw [Arc.pattern,D.embroider_join,(H.wall _).inf,Sb.tensor_eq_inf, ← Sb.tensor_top, ← Sb.top_tensor]
  erw [← b.wall_left _ (D.formula_pattern p) w', ← b.wall_right _ (D.formula_pattern q) w]
  erw [← (H.wall _).extend (g.into_star (.inl w w')),
    ← (H.wall _).extend (g.into_star (.inr w w'))]
  rfl

omit [TensorMeasured C] in
lemma shuttle_iso (p : Matching w) (e : w.Iso w') :
    H.shuttle (p.reindex e) = (e.coh H.slot).hom.push (H.shuttle p) := by
  unfold shuttle
  rw [Arc.pattern, D.embroider_iso, ← b.wall_turn _ e (D.formula_pattern p)]
  erw [← (H.wall _).extend (g.into_star e.emb)]
  rfl

lemma shuttle (p : Matching w) : H.shuttle p = H.theater.matched p := by
  induction p with
  | unit =>
    rw [House.shuttle, Arc.pattern, D.embroider_unit, (H.wall _).full]
    rfl
  | pair => rfl
  | join _ _ h k => rw [b.shuttle_join, h,k]; rfl
  | reindex _ _ h => rw [b.shuttle_iso, h]; rfl

lemma sectorRecipe {ι : Type} (r : Roster w E ι) (i) :
    (H.hall w E).view (g.star w) (D.flag r i) = H.theater.sector r i := by
  rw [Arc.flag, b.paint _ _ (D.formula_pattern _), b.scales.exact.sub_range]
  rw [Stage.sector, ← b.shuttle]
  rfl

end Built
end House
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
