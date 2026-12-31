module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessScript
public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf.Numbered
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard

/-!
# The Hasse wallet at a desk

Here the ordinary wallet on the full atlas is defined by an explicit
point formula; later we identify it via cables with a family on the
groupoid and compute its price class. `Shelf.pair` is the general
version with an arbitrary bank matrix (for instance for the plane
measurements).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Profile

namespace Shelf

variable {p : ℕ} [Fact p.Prime]
    {A B : Type} [CommRing A] [CommRing B] [ZeroCast A p] [PerfectRing A p]
    [ZeroCast B p] [PerfectRing B p]
    {m n : ℕ} {E L : Type} (r : Shelf (Fin n) m E L)

/-- Packed pair determined by the bank matrix. For `AinfQ p (Cp p)`
this is definitionally `MeterTree.basePair D (r.fill Z)`. -/
def pair (D : ℕ) (Z : L → Gauge m E (Laurent p A)) :
    Hasse.Pair p D n A :=
  ⟨Lat.std p n A, MatUnit.map (algebraMap _ _) (r.fill Z)⟩

lemma map_pair (D : ℕ) (Z : L → Gauge m E (Laurent p A)) (f : A →+* B) :
    (r.pair D Z).map f =
      r.pair D (fun i => Gauge.map (Laurent.map f) (Z i)) := by
  rw [pair, pair, ← map_fill]
  apply Hasse.Pair.ext (Lat.map_std _)
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Ghost.map_laurent f ((r.fill Z).val i j)

end Shelf

namespace Wall.Shape

variable {R : Roster} (S : Shape R) (i : R.I) {A B : R.Alg}

/-- Full Laurent detail for a slot. -/
def detail (x : S.atlas ⊤ A) : (S.profile i).VertexData (Laurent R.p A) :=
  VertexData.map (R.jetRat A) (x i)

lemma map_detail (f : A ⟶ B) (x : S.atlas ⊤ A) :
    VertexData.map (Laurent.map f.hom.toRingHom) (S.detail i x) =
      S.detail i ((S.atlas ⊤).map f x) :=
  congrArg (fun t => VertexData.map t (x i)) (R.map_jetRat f)

variable [PerfectRing A R.p] [PerfectRing B R.p]

def voucher (D : ℕ) {b} (d : (S.profile i).Desk b) (x : S.atlas ⊤ A) :
    ((S.profile i).spec b).Bank (Laurent R.p A) :=
  (S.profile i).script R.σ D (S.detail i x) d

variable (D : ℕ) {b : Option (S.profile i).Aux}

lemma map_voucher (d : (S.profile i).Desk b) (f : A ⟶ B) (x : S.atlas ⊤ A) :
    ((S.profile i).spec b).map (Laurent.map f.hom.toRingHom) (S.voucher i D d x) =
      S.voucher i D d ((S.atlas ⊤).map f x) := by
  rw [voucher, voucher, map_script, S.map_detail]

def wallet (d : (S.profile i).Desk b) {n} (r : ((S.profile i).spec b).shelf (Fin n))
    (x : S.atlas ⊤ A) : Hasse.Pair R.p D n A :=
  r.pair D (S.voucher i D d x)

lemma map_wallet (d : (S.profile i).Desk b) {n} (r : ((S.profile i).spec b).shelf (Fin n))
    (f : A ⟶ B) (x : S.atlas ⊤ A) :
    (S.wallet i D d r x).map f.hom.toRingHom =
      S.wallet i D d r ((S.atlas ⊤).map f x) := by
  rw [wallet, wallet, Shelf.map_pair, ← S.map_voucher i D d f]; rfl

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
