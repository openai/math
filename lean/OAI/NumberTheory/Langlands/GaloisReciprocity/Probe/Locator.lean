module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchPressure
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Dictionary for finite split ports

For split places over a rational prime, every conjugated localization on
the mask describes one place of the number field, and conversely.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {q : Nat.Primes}

structure Neighbor (L : Port K q) (s : Split (fieldMask e) q.val) (u : K)
    (v : FinPlace F) where
  prime : v.p = q
  f : WP q →ₜ* LocalWeil v.Comp
  surj : Function.Surjective f
  compatible : WeilDegree.Compatible f.toMonoidHom
  gal (w : WP q) :
    IsConj (fieldMask.toAbs e (s.loc (L.place u) (toGalois _ w)))
      (v.loc.galMap (toGalois _ (f w)))
  loc (P : Param (ZF K e)) : P.TimeTrivial →
    (fieldMask.compact e P).comp (L.lift s u) =
      (P.locFin v).comp (f.prodMap (.id _))

class Locator (L : ∀ q, Port K q) : Prop where
  find {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {q : Nat.Primes}
    (s : Split (fieldMask e) q.val) :
    (∀ u, ∃ v, Nonempty (Neighbor (L q) s u v)) ∧
      (∀ v : FinPlace F, v.p = q → ∃ u, Nonempty (Neighbor (L q) s u v))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
