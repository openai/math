module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Facet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TiedLace
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TrailDraw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps

/-!
# Moving the facets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

theorem facet_left (j : Alphabet) (x : L.Cut X i) :
    L.facet s ((L.base.slot X).push (.left i j) x) = (L.r s).lhs b j (L.facet s x) := by
  apply L.facet_eq
  rw [(L.good s).read_push]
  exact (L.trail s x).left b j

theorem facet_right (j : Alphabet) (x : L.Cut X i) :
    L.facet s ((L.base.slot X).push (.right j i) x) = (L.r s).rhs b j (L.facet s x) := by
  apply L.facet_eq
  rw [(L.good s).read_push]
  exact (L.trail s x).right b j

theorem facet_gate (g : i.Gate j) (x : L.Cut X i) :
    L.facet s ((L.base.slot X).push g.port x) =
      (L.r s).M.panIso (b.name g) (L.facet s x) := by
  apply L.facet_eq
  rw [(L.good s).read_push]
  exact (L.trail s x).gate b g

theorem facet_st (X : Shape c.sky) (d : S.Cut i) :
    L.facet s ((L.base.slot X).st d) =
      (L.r s).drop c (s.form X.thick) (crumb T b d) := by
  obtain ⟨w,hw⟩ := exists_gt (s.form X.thick).mass
  apply Trail.eq_of (L.trail s _) ((L.r s).trail_draw c Braced.valid _ _) hw
  rw [(L.good s).read_st hw, (facts c A).resize_eq _ ((facts c A).draw ..) (max_lt hw hw)]
  rfl

theorem facet_top : L.facet s (⊤ : L.Cut X i) =
    (L.r s).letter c (s.form X.thick) _ := by
  rw [← (L.base.slot X).st_top,facet_st,crumb_top T Braced.valid,drop,red_bot]

theorem facet_bot : L.facet s (⊥ : L.Cut X i) = ⊤ := by
  rw [← (L.base.slot X).st_bot,facet_st,crumb_bot T Braced.valid,drop,red_top]

theorem stroke {w : NNReal} (x : L.Cut X i) (hw : s.mass X.thick < w) :
    Stroke c (L.r s).x w ((L.r s).stamp w (L.facet s x)) ((L.deck s).read x w) :=
  (L.trail s x).stroke (by rw [s.mass_form]; exact hw)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
