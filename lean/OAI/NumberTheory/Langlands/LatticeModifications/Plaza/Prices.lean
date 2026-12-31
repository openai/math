module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.AF.Untri
public import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Selling a price from the later tube

For use with Placement price credentials.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.CategoryTheory DG Lab

set_option autoImplicit false

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

/-- Display back to the earlier chamber at an actual (open-tube)
price there, using likewise a tube price here.

We package this condition on a chamber comparison arrow together
with its being an isomorphism.
-/
structure PricesBack (x : L.Venue) (y : M.Venue) (e : x.C ⟶ y.C) : Prop where
  iso : IsIso e
  display [IsIso e] {z} : z ∈ L.tube → ∃ w ∈ M.tube,
    (y.P.price w).Display (x.P.price z) (acFunctor (inv e).h).untri

/-- The display for use through a placement, in its orientation. -/
theorem display_back {x : L.Venue} {y : M.Venue} {e : x.C ⟶ y.C} [IsIso e]
    {z w} (s : e.Shows (x.P.price z) (y.P.price w) 1) :
    (y.P.price w).Display (x.P.price z) (acFunctor (inv e).h).untri := by
  have t := s.inv
  rw [inv_one] at t
  exact DMap.shows_one.mp t

theorem PricesBack.of_passport {x : L.Venue} {y : M.Venue} {p : Route ι κ}
    {e : x.C ⟶ y.C} [IsIso e]
    (l : x.Staffed) (r : y.Staffed) (h : x.Passport y p 1 e)
    (a : y.P.Admits L p) : PricesBack x y e where
  iso := inferInstance
  display hz := by
    obtain ⟨w, hw⟩ := a.exists_redeems hz
    exact ⟨w, hw.mem, display_back (h.shows l.bench r.bench hz hw)⟩

theorem PricesBack.trans {τ : Type} {N : Lab τ}
    {x : L.Venue} {y : M.Venue} {v : N.Venue}
    {e : x.C ⟶ y.C} {f : y.C ⟶ v.C}
    (h : PricesBack x y e) (k : PricesBack y v f) :
    PricesBack x v (e ≫ f) := by
  have := h.iso
  have := k.iso
  refine ⟨inferInstance, ?_⟩
  intro _ _ hz
  obtain ⟨_, hw, p⟩ := h.display hz
  obtain ⟨_, ha, q⟩ := k.display hw
  have a := (DMap.shows_one (F := inv f)).mpr q
  have b := (DMap.shows_one (F := inv e)).mpr p
  have s := a.trans b
  rw [one_mul] at s
  refine ⟨_, ha, ?_⟩
  rw [IsIso.inv_comp]
  exact DMap.shows_one.mp s

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
