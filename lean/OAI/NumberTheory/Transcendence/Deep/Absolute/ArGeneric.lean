module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArMove
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Recentering

/-!
# Arithmetic and generic structure pairs
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Deep.arSpace

variable {A k : Type} [CommRing A] [Field k]
variable {ι : A →+* k} {p : ℕ}

def recentGeneric (h : ∀ b : k, ∃ (m : ℕ) (a : A), b * p ^ m = ι a)
    (X : SchFT k) :
    Recenter ((arSpace ι).obj X) (.invert p) ((arSpace (RingHom.id k)).obj X) where
  left := 𝟙 _
  hc := by
    simpa only [hom, Sp.map_id, Category.comp_id, Category.id_comp] using
      HasCenter.invertSpec (X := (arSpace ι).obj X) p ι h (𝟙 (Sp A)) X.π
        (Category.comp_id _).symm

lemma small_generic (hp : IsUnit (p : k)) {X : SchFT k}
    (x : ValPoint ((arSpace (RingHom.id k)).obj X)) : x.idx.atScale (.invert p) = x.idx.small :=
  x.idx.atScale_invert_eq p (by simpa using hp.map (Scheme.pt.toRingHom x.smallPt))

universe v w

lemma generic_nQiso
    (h : ∀ b : k, ∃ (m : ℕ) (a : A), b * p ^ m = ι a)
    (hp : IsUnit (p : k))
    {X : SchFT k}
    (hc : CohCompactSite.{_,v,w} (ValSite ((arSpace ι).obj X)))
    {P : CxSh.{_,w} (ValSite ((arSpace ι).obj X))}
    {Q : CxSh.{_,w} (ValSite ((arSpace (RingHom.id k)).obj X))}
    (a : P.BoundedBelow) (b : Q.BoundedBelow)
    (u : P.Arrow Q) (e : u.base = ValSite.map ((generic ι).app X))
    (hu : ∀ y, (u.app y).NQiso p)
    (ht : ∀ x : ValPoint ((arSpace ι).obj X),
      ((x.widenGen (.invert p)).actCx P).NQiso p) :
    u.rg.NQiso p := by
  let : ((arSpace ι).obj X).right.IsSeparated :=
    inferInstanceAs ((Sp A).IsSeparated)
  exact (recentGeneric h X).nQiso_rg ((generic ι).app X) (Category.id_comp _)
    (Category.id_comp _) (small_generic hp) hc a b u e hu ht

end OAI.NumberTheory.Transcendence.Deep.arSpace
