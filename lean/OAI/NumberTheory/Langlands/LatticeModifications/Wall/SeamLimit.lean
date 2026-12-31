module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SeamActor
public import OAI.NumberTheory.Langlands.LatticeModifications.MerLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mist

/-!
# The limit of evaluations of the seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Filter CategoryTheory Shape

variable {R : Roster} {S : Shape R}

lemma Shape.Changes.inj_via_lens {A B : Type} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (map f : S.Changes A → S.Changes B) :=
  fun _ _ h => ext_lens fun _ => hf (by rw [← lens_map, ← lens_map, h])

namespace Shape.Actor

variable {A B : R.Alg}

abbrev uncast : S.Actor ⊤ A →* S.Changes (WittVector R.p A) :=
  Changes.map (R.unjet A)

lemma uncast_map (f : A ⟶ B) (x : S.Actor ⊤ A) :
    uncast (map f x) = Changes.map (WittVector.map f.hom.toRingHom) (uncast x) :=
  congrArg (Changes.map · x) (show (R.unjet B).comp (R.jetMap ⊤ f) =
    (WittVector.map f.hom.toRingHom).comp (R.unjet A)
    from (RingHom.ext (R.map_unjet f)).symm)

lemma uncast_bijective [PerfectRing A R.p] :
    Function.Bijective (uncast (S := S) (A := A)) :=
  ⟨Changes.inj_via_lens unjet_bijective.1,fun y =>
    ⟨Changes.map (jetInv A) y, congrArg (Changes.map · y) unjet_jetInv⟩⟩

end Shape.Actor

open scoped Ultra

lemma Shape.Changes.lens_one_digit {A : Type} [CommRing A] [Algebra R.k A] [PerfectRing A R.p]
    (k : S.Lens) (n : ℕ) :
    (((1 : S.Changes (WittVector R.p A)).lens k).digit n : A) =
      algebraMap R.k A (((1 : S.Changes (WittVector R.p R.k)).lens k).digit n) := by
  rw [← WittVector.map_digit, ← lens_map, map_one]

namespace BG

open AlgebraicGeometry.Langlands

variable {O : Layer S} {X : Special O} {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {I : Type} {Δ : UFrame I} {F : FieldOver R.toGround}
  (b : BG X D T) (Z : TwoStage F Δ)
  (β : I → CFF.Branch F.K R.k D.F) (hv : ∀ i, (β i).Valid T)

def Tunnel (a : S.Actor ⊤ (CommAlgCat.of R.k Z.W)) : Prop :=
  ∀ k n, Z.generic (((Actor.uncast a).lens k).digit n) =
    Δ.cls fun i => ((b.backdrop.evalActor (β i) (hv i)).lens k).digit n

lemma tunnel_off (h : Mist.Off Δ F D β T) : b.Tunnel Z β hv 1 := by
  intro k n
  rw [map_one, Changes.lens_one_digit, Z.generic.commutes]
  apply (Δ.cls_eq (x := fun _ => algebraMap R.k F.K _)).mpr
  exact Filter.Eventually.mono h fun _ hi => by rw [Backdrop.evalActor_off _ _ _ hi,
    Changes.lens_one_digit (A := F.K)]

lemma tunnel_focus {w : D.Places} (h : Mist.Focus Δ F D β w)
    (m : Mist Δ F D β Set.univ) :
    b.Tunnel Z β hv (Actor.map (CommAlgCat.ofHom (m.gen Z)) (b.seam w)) := by
  intro k n
  rw [Actor.uncast_map, show Actor.uncast (b.seam w) = _ from (b.genActor_seam w).symm,
    Changes.lens_map, WittVector.map_digit]
  exact (m.generic_gen Z _).trans (Δ.cls_eq.mpr (by
    unfold Mist.Focus at h
    filter_upwards [h, m.valid] with i hi mi
    rw [Backdrop.evalActor_on _ _ _ (mi trivial), hi, Changes.lens_map,
      WittVector.map_digit]
    exact (D.evalField_apply ..).symm))

end BG
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
