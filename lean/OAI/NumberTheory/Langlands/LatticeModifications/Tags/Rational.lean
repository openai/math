module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Map
public import OAI.NumberTheory.Langlands.Witt.Laurent

/-!
# Rational Witt tag systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n : ℕ} {E : Type} (p : ℕ) [Fact p.Prime]
  (P : Profile n E) (π : E ≃ E)
  (A : Type) [CommRing A] [ZeroCast A p]

def rational : Tags P (WittVector p A) (Laurent p A) where
  perm := π
  frobA := WittVector.map (pfrob A p)
  frob := Laurent.map (pfrob A p)
  frob_algebraMap := Laurent.map_of _
  tag _ := p
  unit _ := by rw [map_natCast]; exact Laurent.isUnit_p

lemma rational_z (i) : (rational p P π A).z i = Laurent.pu p A :=
  Units.ext (map_natCast (Laurent.of (R := A)) _)

variable {A} {B C : Type} [CommRing B] [ZeroCast B p] [CommRing C] [ZeroCast C p]

def rationalHom (f : A →+* B) :
    Hom (rational p P π A) (rational p P π B) :=
  have h : f.comp (pfrob A p) = (pfrob B p).comp f := RingHom.ext fun _ => map_pow f _ _
  { base := WittVector.map f
    ambient := Laurent.map f
    square := Laurent.map_of _
    tag _ := map_natCast _ _
    perm := rfl
    frobA := DFunLike.congr_fun (congrArg WittVector.map h)
    frob := DFunLike.congr_fun ((Laurent.map_comp ..).symm.trans
        ((congrArg Laurent.map h).trans (Laurent.map_comp ..))) }

lemma rationalHom_id :
    rationalHom p P π (RingHom.id A) = .id (rational p P π A) :=
  Hom.ext rfl Laurent.map_id

lemma rationalHom_comp (f : A →+* B) (g : B →+* C) :
    rationalHom p P π (g.comp f) = (rationalHom p P π g).comp (rationalHom p P π f) :=
  Hom.ext rfl (Laurent.map_comp ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Tags
