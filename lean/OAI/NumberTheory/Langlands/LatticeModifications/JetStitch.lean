module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Extending a jet through a given full jet -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

section
variable {p : ℕ} [Fact p.Prime] {l : ℕ∞} {A B : Type} [CommRing A] [CommRing B]

namespace JetRing

def stitch (x : JetRing p ⊤ A) (y : JetRing p l A) : JetRing p ⊤ A :=
  of (out (y - lower le_top x)) + x

lemma lower_stitch (x : JetRing p ⊤ A) (y : JetRing p l A) :
    lower le_top (stitch x y) = y := by
  rw [stitch,map_add,lower_of,of_out,sub_add_cancel]

lemma stitch_lower (x : JetRing p ⊤ A) : stitch x (lower (l := l) le_top x) = x := by
  have : out (0 : JetRing p l A) = 0 := by
    ext i
    simp [out_coeff]
  rw [stitch,sub_self,this,map_zero,zero_add]

lemma map_stitch (f : A →+* B) (x : JetRing p ⊤ A) (y : JetRing p l A) :
    map f (stitch x y) = stitch (map f x) (map f y) := by
  rw [stitch,stitch,map_add,map_of,← out_map,map_sub,lower_map]

end JetRing

namespace Gauge
variable {n : ℕ} {E : Type} [ZeroCast A p] [ZeroCast B p]
  (h : 0 < l) (x : Gauge n E (JetRing p ⊤ A)) (y : Gauge n E (JetRing p l A))

def stitch (h : 0 < l) (x : Gauge n E (JetRing p ⊤ A)) (y : Gauge n E (JetRing p l A)) :
    Gauge n E (JetRing p ⊤ A) :=
  fun e =>
    let z := Matrix.of (fun i j => JetRing.stitch (matrix x e i j) (matrix y e i j))
    have eq : (JetRing.residue (h.trans_le le_top)).mapMatrix z =
        (JetRing.residue h).mapMatrix (matrix y e) := by
      ext i j
      change JetRing.residue (h.trans_le le_top) (JetRing.stitch _ _) = _
      rw [← JetRing.residue_lower h le_top,JetRing.lower_stitch]
      rfl
    have : IsUnit z := by
      rw [JetRing.matrix_isUnit_iff (h.trans_le le_top),eq,
        ← JetRing.matrix_isUnit_iff]
      exact (y e).isUnit
    this.unit

lemma lower_stitch : map (JetRing.lower le_top) (stitch h x y) = y :=
  matrix_injective (funext fun _ => Matrix.ext fun _ _ => JetRing.lower_stitch ..)

lemma stitch_lower : stitch h x (map (JetRing.lower le_top) x) = x :=
  matrix_injective (funext fun _ => Matrix.ext fun _ _ => JetRing.stitch_lower _)

lemma map_stitch (f : A →+* B) :
    map (JetRing.map f) (stitch h x y) = stitch h (map (JetRing.map f) x) (map (JetRing.map f) y) :=
  matrix_injective (funext fun _ => Matrix.ext fun _ _ => JetRing.map_stitch ..)

end Gauge
end


namespace Wall.Shape
open CategoryTheory Profile

variable {R : Roster} {S : Shape R} {l : ℕ∞} (h : 0 < l)

namespace Matrices

variable {A B : Type} [CommRing A] [CommRing B] [ZeroCast A R.p] [ZeroCast B R.p]
  (x : S.Matrices (JetRing R.p ⊤ A)) (y : S.Matrices (JetRing R.p l A))

def stitch (h : 0 < l) (x : S.Matrices (JetRing R.p ⊤ A)) (y : S.Matrices (JetRing R.p l A)) :
    S.Matrices (JetRing R.p ⊤ A) :=
  fun i => (fun j => Gauge.stitch h ((x i).before j) ((y i).before j),
    Gauge.stitch h (x i).last (y i).last)

lemma lower_stitch : map (JetRing.lower le_top) (stitch h x y) = y :=
  funext fun _ => VertexData.ext (fun _ => Gauge.lower_stitch h ..) (Gauge.lower_stitch h ..)

lemma stitch_lower : stitch h x (map (JetRing.lower le_top) x) = x :=
  funext fun _ => VertexData.ext (fun _ => Gauge.stitch_lower h ..) (Gauge.stitch_lower h ..)

lemma map_stitch (f : A →+* B) :
    map (JetRing.map f) (stitch h x y) = stitch h (map (JetRing.map f) x) (map (JetRing.map f) y) :=
  funext fun _ => VertexData.ext (fun _ => Gauge.map_stitch h ..) (Gauge.map_stitch h ..)

end Matrices

variable {A B : R.Alg} (x : S.atlas ⊤ A) (y : S.atlas l A)

def stitch (h : 0 < l) (x : S.atlas ⊤ A) (y : S.atlas l A) : S.atlas ⊤ A :=
  Matrices.stitch h x y

lemma forget_stitch : (S.forget le_top).app (stitch h x y) = y :=
  Matrices.lower_stitch h x y

lemma stitch_forget : stitch h x ((S.forget le_top).app x) = x :=
  Matrices.stitch_lower h x

lemma map_stitch (f : A ⟶ B) :
    (S.atlas ⊤).map f (stitch h x y) = stitch h ((S.atlas ⊤).map f x) ((S.atlas _).map f y) :=
  Matrices.map_stitch h x y (core.map R.p f).hom.toRingHom

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
