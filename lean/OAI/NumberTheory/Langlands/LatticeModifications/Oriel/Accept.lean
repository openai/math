module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Debt
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Corner
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recover

import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Emerge

/-!
# Criterion for recovering one record by positive lifting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Flight

variable {ι κ : Type} {L : Lab ι} {K : Lab κ}
  {A : Scene L} {m : Seal.Mode} {V : Venue K} {p : Route ι κ}
  {g : A.seed.Rep V.C.Obj} {w : A.seed.Obj} {Y : V.C.Obj} {b : Y ⟶ g.obj w}

variable {σ : Type} {d : σ → ℕ} {M : Metal}
variable {E : Ac.{0}} [Abel E] [Measured E] {H : AF M.C.triCat.ac E}

/-- The edge over the seed identified via a ticket. -/
abbrev edge {F : (A.sec m).C ⟶ (V.defer L p).C}
    (i : (A.gen m).post F.h ≅ g.post (V.delay L p).h)
    (b : Y ⟶ g.obj w) : (V.delay L p).h.obj Y ⟶ F.h.obj ((A.gen m).obj w) :=
  (V.delay L p).h.map b ≫ i.inv.app w

set_option backward.isDefEq.lazyProjDelta false in -- Faster corner evaluation unification
theorem accept {F} (t : A.Ticket m V p g 1 F)
    (i : (A.gen m).post F.h ≅ g.post (V.delay L p).h)
    (j : Light (V.defer L p).C M d) (h : M.price.Zeroth H) (c : σ → ℚ)
    (path : (corner j H c).Path (C := (A.sec m).C.triCat) F.h)
    {a} (l : Sky.Left a)
    (green : ∀ x, a ≤ x → Green M ((sight j (x+c)).map (edge i b)))
    (pay : Affordable (corner j H c) (C := (A.sec m).C.triCat)
      F.h ((A.gen m).obj w) ((corner j H c).map 0 (edge i b)).range) :
    ∃ B f, Recover A m V p g w b (X := B) f := by
  obtain ⟨_,_,tri⟩ := (V.defer L p).C.triCat.cone (edge i b)
  obtain ⟨_,e,_,hu⟩ := lift_one path tri l
    ((corner_lit j h ..).mpr (fun x hx => (green x hx).2.1))
    ((corner_lit j h ..).mpr (fun x hx => (green x hx).1))
    ((corner_lit j h ..).mpr (fun x hx => (green x hx).cone (sight_exact j _ tri)))
    pay
  exact emerge t i tri e hu

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
