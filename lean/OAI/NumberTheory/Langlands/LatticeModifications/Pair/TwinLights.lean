module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album

/-!
# Twin lights

Midpoint input for the Bare/Paid passage criterion. We are drawing
a width raster in the *middle* (collapsed width) category, using
lights coherently matching bare and paid readings.
No detection on the paid side by width readings is required.

On each atom of that width raster we ask viewer squares, meeting in
the middle. The coefficient category there can be enlarged, e.g.,
to use diagonal extension. On empty seeds we ask a wire reading
isomorphism matched across these squares.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac

variable {C D M E E' : Ac.{0}}

/-- The two viewer squares, meeting in the middle.
The wire comparison is from ordinary to paid. -/
def TwinReads {w : C} {y : D}
    (p : AF C M) (q : AF D M) (seat : IsoA (p w) (q y)) (ext : AF E E')
    (read : AF M E') (v : AF C E) (u : AF D E)
    (δ : IsoA (v w) (u y)) : Prop :=
  ∃ a : AI (v.seq ext) (p.seq read), ∃ b : AI (u.seq ext) (q.seq read),
    (a.app w).hom ≫ₐ read.map seat.hom = ext.map δ.hom ≫ₐ (b.app y).hom

section

variable {S : Ac.{0}} {F : AF S E}
    {X Y Z : TriCat.{0}} {I J : Type*} {ι : Type} {dims : ι → ℕ}
    [Finite ι] [Abel E'] [Measured E']

/-- Twin readings, meeting at a positive width raster. -/
def TwinLights {s : Panel dims}
    (v : Album F X I) (u : Album F Y J) (left : s.Point → I) (right : s.Point → J)
    (p : AF X.ac Z.ac) (q : AF Y.ac Z.ac) (ext : AF E E') (b : Budget) (price : Price Z)
    (δ : ∀ x, IsoA (F (v.wire (left x))) (F (u.wire (right x)))) : Prop :=
  ∃ r : Raster s Z E', ∃ seat : IsoA (p v.seed) (q u.seed),
    (r.screen b).Projects price ∧
    ∀ x, TwinReads p q seat ext (r.view x) (v.view (left x)) (u.view (right x))
      ((v.read _).symm.trans ((δ x).trans (u.read _)))

end

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
