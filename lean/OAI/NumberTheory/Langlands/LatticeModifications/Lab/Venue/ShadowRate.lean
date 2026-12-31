module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Shadow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.SleeveRule
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Proxy charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory DG

variable {I ι κ : Type} {L : Lab ι} {M : Lab κ} {U : UFrame I}
    {V : I → Venue L} {W : I → Venue M}
    {A B : DGCat.{0}}

lemma shadow_exists (f : A ⟶ (mix U V).C) (x : A.Obj)
    (v : (Catalog.family U V).bup.Valid) : ∃ y, Shadow U V f x y := by
  obtain ⟨r, ⟨i⟩⟩ := v.exists_rep (f.h.obj x)
  exact ⟨r.1, r, ⟨i.symm⟩, .of_forall fun _ => ⟨Iso.refl _⟩⟩

open Topology

variable {H : Venue L} {g : H.C ⟶ (mix U V).C}
    {p : H.C.Obj → ℂ} {q : ∀ i, (V i).C.Obj → ℂ} [BookLaw]

lemma Sleeve.shadow (h : Sleeve U V g p q) (x : H.C.Obj) :
    ∃ y, Shadow U V g x y :=
  shadow_exists g x h.solvent.valid

lemma Sleeve.rate (h : Sleeve U V g p q) {x y}
    (s : Shadow U V g x y) :
    Tendsto (fun i => q i (y i)) U.f (𝓝 (p x)) := by
  obtain ⟨r, ⟨j⟩, jr⟩ := s
  refine (h.tendsto j).congr' ?_
  filter_upwards [jr, h.solvent.summable.eventually] with i hr a
  exact IsCharge.iso a hr.some

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
