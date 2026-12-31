module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.CheapVia
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-!
# A passport between two books
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
open CategoryTheory DG Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
variable [Price.InitialAPI] [BookLaw]
variable {A : I → Venue L} {p : Route ι κ} {x : ℝ}

theorem CheapVia.manifest {r : V.Reindex U} {B : J → Venue M}
    {f} {s : J → ℝ} (c : CheapVia r A B f)
    (t : Tendsto s V.f (𝓝 x)) (hp : 0 < x)
    (k : ∀ᶠ j in V.f, (A (r j)).Passport (B j) p (s j) (f j)) :
    (family U A).book.Passport (family V B).book p x
      ((family U A).bup.send (family V B).bup r f) := by
  have safe := k.exists.choose_spec.safe
  refine ⟨safe,fun {z} hz => ?_⟩
  exact (Send.of_quotes r.tendsto hp t
    (.of_forall fun j => (one_mul _).trans (mul_one (s j)).symm)
    (k.mono fun _ q => q.quotes hz)).quotes
      c.src.choose_spec.inPrint c.tgt.choose_spec.inPrint hz (safe.maps_closed hz) c.via

theorem Cheap.manifest {B : I → Venue M}
    {f} {s : I → ℝ} (c : Cheap U A B f)
    (t : Tendsto s U.f (𝓝 x)) (hp : 0 < x)
    (k : ∀ᶠ i in U.f, (A i).Passport (B i) p (s i) (f i)) :
    (family U A).book.Passport (family U B).book p x
      ((family U A).bup.send (family U B).bup id f) :=
  CheapVia.manifest (r := .id U) ⟨c.src,c.tgt,c.bound⟩ t hp k

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
