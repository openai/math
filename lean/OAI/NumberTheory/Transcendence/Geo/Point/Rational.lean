module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Limits
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-! # Maps to Spec ℚ -/

public section

open CategoryTheory Limits
namespace AlgebraicGeometry.Sp

variable {X Y : Scheme.{0}} {A : Type} [CommRing A]

instance : Subsingleton (X ⟶ Sp ℚ) :=
  ⟨fun _ _ => Sp.adj.injective (Subsingleton.elim ..)⟩

instance : Subsingleton ((Sp ℚ).pt A) :=
  ⟨fun _ _ => Scheme.pt.ext (Subsingleton.elim ..)⟩

lemma isPullback_rat (f : X ⟶ Sp ℚ) (g : Y ⟶ Sp ℚ) :
    IsPullback prod.fst prod.snd f g := by
  refine .mk' (Subsingleton.elim ..) (fun _ _ _ => prod.hom_ext) ?_
  exact fun _ a b _ => ⟨prod.lift a b, prod.lift_fst .., prod.lift_snd ..⟩

end AlgebraicGeometry.Sp
