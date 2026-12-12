module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceSpec
import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceCompactify
import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceTangent

/-!
# Surface assembly proof

* Coheight: localize on the base at a stalk. The hypothesis on maximals
  still holds there by generalizing. In this affine setting pass to components
  one at a time, then usual going-down.
* Flat: Serre criterion on a surface (via Shared Serre) and miracle flatness.
* Normalization: for a generic point of a normal integral scheme,
  normalization in its own function field is trivial; in a finite extension,
  finite (Noetherian, char 0 at the generic). Thus the map from spectrum
  of function field has integral LLP.
* Components: normal locally Noetherian schemes split into integral clopens.
  Use LLP to extend through finite morphisms.
* Compactify: componentwise, normalize projective line in the covering
  function field. This recovers the cover over the open by uniqueness of
  LLP+integral factorization (LLP survives smooth base change per Deep.PBC).
  Apply flatness since normalization is normal, finite, dominant and integral
  on each piece.
* Tangent criterion: unramified and dimension inequality over regular
  implies source regular (embedding dimension), flat (miracle), étale.
-/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

public theorem Theory.assemblyStep : Theory where
  coheight := Surface.coheight
  lift := Surface.lift
  compactify := Surface.compactify
  normal := Surface.normal
  etaleAt := Surface.etaleAt

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
