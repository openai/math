module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Data
public import OAI.NumberTheory.ShaFiniteness.Bundle.Relax

/-!
# Horizontal relaxation: the frame

We work with a family of weak curves indexed by a score scale.
In a stage portal for each constituent category, a family of
bundles gives cold and hot links transferring lattices and reductions
to a fixed face (see also `Faces`). The weak curve to be built
on top of this frame will produce relaxed coats for these faces.
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ}

/-- A family of bundles in a family of curves. -/
abbrev BundleFam (W : I → WC wt) := ∀ i, (W i).Bundle

variable {W : I → WC wt}

namespace BundleFam

abbrev obj (A : BundleFam W) : ObFam (fun i => (W i).C) := fun i => (A i).obj

abbrev loc (A : BundleFam W) (v) : TowerFam (fun i => (W i).motion v) := fun i => (A i).loc v

abbrev prod (A B : BundleFam W) : BundleFam W := fun i => (A i).prod (B i)

/-- Observing a degree. -/
def Scores (A : BundleFam W) (s : ScoreScale I) (X : A.obj.Cuts) (r : ℝ) : Prop :=
  (∀ᶠ i in s.filter, (A i).Good (X i)) ∧ s.Reads (fun i => (A i).price (X i)) r

end BundleFam

/-- Retention criterion. -/
structure ScoreScale.FitsBundle (s : ScoreScale I) (A : BundleFam W) : Prop where
  vol : s.Fits A.obj
  mass : s.Bound fun i => (A i).mass
  upper : ∃ g : I → ℝ, s.Bound g ∧ ∀ᶠ i in s.filter, ∀ X, (A i).deg X ≤ ↑(g i)


variable {C : Stage} {H : V → Stage} {s : ScoreScale I}

/-- Relation between target cuts and observed real degrees. -/
def BundleFam.Cap (A : BundleFam W)
    {P : StagePortal s (fun i => (W i).C) C} {x} (c : P.Link A.obj x)
    (u : x.Cut) (r : ℝ) : Prop :=
  ∃ X, c.cut X = u ∧ A.Scores s X r

/-- Stages carrying the links; parameters for the target curve to be built on them. -/
structure PortalFrame (s : ScoreScale I) (W : I → WC wt)
    (C : Stage) {H : V → Stage} (M : ∀ v, (H v).Motion) where
  cold : StagePortal s (fun i => (W i).C) C
  hot (v) : StagePortal s (fun i => (W i).H v) (H v)
  swing (v) : (hot v).Swing (fun i => (W i).motion v) (M v)
  unit (v) : (M v).unit = 1

namespace PortalFrame

variable {M : ∀ v, (H v).Motion} (P : PortalFrame s W C M)

/-- Ready for relaxation onto this fixed face. -/
structure Ready (A : BundleFam W) (F : Contour C M)
    (c : P.cold.Link A.obj F.obj)
    (h : ∀ v, (P.swing v).TLink (A.loc v) (F.loc v)) : Prop where
  fits : s.FitsBundle A
  join (v) : (h v).Join (fun i => (A i).base v) (F.base v)
  track (v X) : (h v).sub (fun i => (A i).red v (X i)) = F.red v (c.cut X)

end PortalFrame

end OAI.NumberTheory.ShaFiniteness
