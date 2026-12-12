module

public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Smoothness of products, and pairing with a section -/

public section
open CategoryTheory
namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X Y : SFT S}

lemma Hom.smooth_π (f : X ⟶ Y) [Smooth f.hom] [Smooth Y.π] : Smooth X.π := by
  rw [← f.over]
  infer_instance

lemma Hom.rdim_π (f : X ⟶ Y) [Etale f.hom] [Smooth Y.π] (x : X.X) :
    X.π.rdim x = Y.π.rdim (f.hom x) := by
  rw [← f.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]

instance smooth_fst [Smooth Y.π] : Smooth (fst X Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y).flip inferInstance

instance smooth_snd [Smooth X.π] : Smooth (snd X Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y) inferInstance

instance smooth_prod [Smooth X.π] [Smooth Y.π] : Smooth (X.prod Y).π :=
  (fst X Y).smooth_π

lemma rdim_prod [Smooth X.π] [Smooth Y.π] (x : (X.prod Y).X) :
    (X.prod Y).π.rdim x = X.π.rdim ((fst X Y).hom x) + Y.π.rdim ((snd X Y).hom x) := by
  rw [← (snd X Y).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_baseChange (prod_pb X Y)]


lemma Cart.smooth_π {u : S ⟶ T} {Z : SFT T} (a : Cart u X Z) [Smooth Z.π] :
    Smooth X.π :=
  MorphismProperty.of_isPullback (P := @Smooth) a.pb inferInstance

lemma Cart.rdim_π {u : S ⟶ T} {Z : SFT T} (a : Cart u X Z) [Smooth Z.π] (x : X.X) :
    X.π.rdim x = Z.π.rdim (a.hom x) :=
  Scheme.Hom.rdim_baseChange a.pb x

lemma rdim_base (x : (base S).X) : (base S).π.rdim x = 0 :=
  Scheme.Hom.rdim_of_etale (𝟙 S) x

lemma isClosedImmersion_section (f : base S ⟶ X) : IsClosedImmersion f.hom := by
  have : IsClosedImmersion (f.hom ≫ X.π) := by
    rw [f.over]
    exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp _ X.π

lemma thomPair_section [IsLocallyNoetherian S] [Smooth X.π] (f : base S ⟶ X) {r : ℕ}
    (h : ∀ x, X.π.rdim x = r) :
    ThomPair f f.offImm r :=
  have := isClosedImmersion_section f
  { f.truePair_offImm with
    smooth := inferInstance
    smooth_closed := inferInstanceAs (Smooth (𝟙 S))
    codim := by intro; rw [h, rdim_base, zero_add] }

end AlgebraicGeometry.SFT
