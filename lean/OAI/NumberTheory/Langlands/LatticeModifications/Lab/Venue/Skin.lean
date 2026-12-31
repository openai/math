module
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.DG.DGCat.Reindex
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.Exact

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
open CategoryTheory DG
variable {I : Type} {L : Lab I} {V : L.Venue}

structure Skin (V : L.Venue) where
  p : V.C.Obj → Prop
  sealed ⦃z⦄ : z ∈ L.tube → (V.P.price z).Sealed p

namespace Skin

variable (k : V.Skin) {z : I → ℂ}

lemma stable : V.C.triCat.Stable k.p := (k.sealed L.base_mem).toStable

def carrier := V.C.full k.p

instance : Stable k.carrier := DGCat.stable_full _ k.stable

def use : k.carrier.Obj ⥤ V.C.Obj where
  obj X := X.val
  map f := f

private lemma use_eq : (show Strict k.carrier V.C from V.C.ι k.p).h = k.use := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  obtain ⟨f, rfl⟩ := k.carrier.π_surjective f
  rw [Strict.h_map_π]
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  rfl

instance : k.use.Full := ⟨fun f => ⟨f, rfl⟩⟩
instance : k.use.Faithful := ⟨fun h => h⟩

private lemma cuts (hz : z ∈ L.tube) : (V.P.price z).Restricts (C := k.carrier.triCat) k.use := by
  let i : Strict k.carrier V.C := V.C.ι k.p
  have he : TriCat.Exact (C := k.carrier.triCat) (D := V.C.triCat) k.use := k.use_eq ▸ i.exact
  refine Price.restricts_of_upper he fun a X => ?_
  exact ⟨⟨_, ((k.sealed hz).cut ((V.P.price z).cut a (k.use.obj X)) X.property).1⟩, ⟨Iso.refl _⟩⟩

@[no_expose] def price (z : I → ℂ) : Price k.carrier.triCat := by
  classical
  exact if hz : z ∈ L.tube then (V.P.price z).restrict k.use (k.cuts hz)
        else (V.P.price _).restrict k.use (k.cuts L.base_mem)

def hull : L.Venue where
  C := k.carrier
  P := {price := k.price, χ := fun X => V.P.χ X.val}

def strict : Strict k.hull.C V.C := V.C.ι k.p

def inc : k.hull.C.Obj ⥤ V.C.Obj := k.use

instance : k.inc.Full := ⟨fun f => ⟨f, rfl⟩⟩
instance : k.inc.Faithful := ⟨fun h => h⟩

lemma strict_h : k.strict.h = k.inc := k.use_eq

lemma display (hz : z ∈ L.tube) : (k.hull.P.price z).Display (V.P.price z) k.inc := by
  change (k.price z).Display (V.P.price z) k.use
  rw [price, dite_eq_left hz]
  exact (k.cuts hz).display

variable {C : Type} [Category.{0} C]

def incl (F : C ⥤ V.C.Obj) (h : ∀ X, k.p (F.obj X)) : C ⥤ k.hull.C.Obj where
  obj X := ⟨_, h X⟩
  map f := F.map f
  map_id := F.map_id
  map_comp := F.map_comp

end Skin
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
end
