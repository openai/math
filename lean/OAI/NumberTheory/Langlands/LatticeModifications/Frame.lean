module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard

/-! # Lifting the endpoint frame -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {A B : CommAlgCat.{0} k}

namespace Orbits

variable {R S : Type} [CommRing R] [CommRing S]

/-- Inclusion of honest Laurent entries into the ghost ambient. -/
abbrev inGhost : Gauge n E (Laurent p R) →* Gauge n E (Ghost p R) :=
  Gauge.map (algebraMap _ _)

lemma map_inGhost (f : R →+* S) (b : Gauge n E (Laurent p R)) :
    Gauge.map (Ghost.map f) (inGhost b) = inGhost (Gauge.map (Laurent.map f) b) :=
  funext fun _ => Units.ext (Matrix.ext fun _ _ => Ghost.map_laurent ..)

open uAtlas

variable {x : std p k σ w l A}

lemma std_base (x : std p k σ w l A) :
    x.val.1.base = latSpace.std p n E A :=
  x.property

lemma std_src (x : std p k σ w l A) :
    x.val.1.path.src = latSpace.std p n E A := by
  rw [x.val.1.src, std_base, latSpace.F_std]

variable [PerfectRing A p]

/-- Columns of a lift of the endpoint frame. -/
def Represents (x : std p k σ w l A) (b : Gauge n E (Laurent p A)) : Prop :=
  x.val.1.clutch = isoJet.pt l (Lats.std p n E A) (inGhost b)

variable {b : Gauge n E (Laurent p A)}

lemma Represents.tgt (h : Represents x b) :
    x.val.1.path.tgt = ((Lats.std p n E A).gauge (inGhost b)).pt := by
  rw [← x.val.1.finish, h, isoJet.tgt_pt]

lemma Represents.map [PerfectRing B p] (h : Represents x b) (φ : A ⟶ B) :
    Represents ((std ..).map φ x) (Gauge.map (Laurent.map φ.hom.toRingHom) b) := by
  change (isoJet ..).map φ x.val.1.clutch = _
  rw [h, isoJet.map_pt, Lats.map_std, map_inGhost]

end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

variable (p k σ w l) in
/-- Inclusion of the atlas over standard lattices. -/
abbrev embedStd : std p k σ w l ⟶ uAtlas p k σ w l :=
  pb.fst ..

lemma std_ext {x y : std p k σ w l A} (h : x.val.1 = y.val.1) : x = y :=
  Subtype.ext (Prod.ext h (Subsingleton.elim ..))

def ofBase (x : uAtlas p k σ w l A) (h : x.base = latSpace.std p n E A) :
    std p k σ w l A :=
  ⟨(x, ⟨⟩), h⟩

def lowerStd (h : l ≤ u) : std p k σ w u ⟶ std p k σ w l :=
  pb.lift (pb.fst .. ≫ returnLeg.lower _ _ _ h) (pb.snd ..)
    (pb.isPullback (foot ..) _).w

@[reassoc (attr := simp)]
lemma lowerStd_embedStd (h : l ≤ u) :
    lowerStd h ≫ embedStd .. = embedStd p k σ w u ≫ returnLeg.lower _ _ _ h :=
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
