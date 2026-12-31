module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicTravel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Dial

/-!
# Matrices to read through-layouts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

@[ext]
structure Stave (P : Profile n E) (a : Mosaic P.word) (A : Type) [CommRing A] where
  x : P.VertexData A
  brow : a.Block → Mat n A

namespace Stave

variable (s : Stave P a A)

def map (f : A →+* B) (s : Stave P a A) : Stave P a B where
  x := VertexData.map f s.x
  brow b := send f (s.brow b)

lemma map_id : map (RingHom.id A) s = s := rfl

lemma map_comp (f : A →+* B) (g : B →+* C) :
    map (g.comp f) s = map g (map f s) := rfl

/-- Output columns; heads at block vertices. -/
def leaf (b : a.Block) (v : b.val.Vertex) :=
  (s.brow b).val * b.val.pre 0 s.x.input v

/-- Output columns for an auxiliary kernel. -/
def tail (i : P.Aux) : Matrix (Fin (P.dim i + 1)) (Fin (P.dim i + 1)) A :=
  (s.x.before (.inr i) ()).val * (P.step (.inr i)).shrink 0 ()

lemma map_leaf (f : A →+* B) (b : a.Block) (v) :
    f.mapMatrix (s.leaf b v) = (map f s).leaf b v := by
  rw [leaf, map_mul, map_pre, map_zero]
  rfl

lemma map_tail (f : A →+* B) (i : P.Aux) :
    f.mapMatrix (s.tail i) = (map f s).tail i := by
  have h := (P.step (.inr i)).map_shrink f 0
  rw [map_zero] at h
  rw [tail, map_mul, tail, ← h]
  rfl

/-- Two staves differ only by column operations in each result. -/
structure Encore (s s' : Stave P a A) : Prop where
  leaf (b : a.Block) (v) : ∃ g : Mat n A, s'.leaf b v * g.val = s.leaf b v
  tail (i : P.Aux) : ∃ g : Mat (P.dim i + 1) A, s'.tail i * g.val = s.tail i

lemma leaf_rel (s' : Stave P a A) {g} (hx : Input.Related 0 s.x.input s'.x.input g)
    (b : a.Block) (hb : s'.brow b * g (b.val.vertex 0) b.val.factor = s.brow b)
    (v) :
    s'.leaf b v * (g (b.val.vertex v) b.val.factor).val = s.leaf b v := by
  have h := b.val.relates_pre v hx
  rw [Gauge.matrix_apply, Gauge.matrix_apply] at h
  rw [leaf, mul_assoc, h, leaf, ← hb, Units.val_mul, ← mul_assoc]

lemma tail_rel (s' : Stave P a A) (i : P.Aux)
    {src dst : Gauge (P.size (.inr i)) (P.Factors (.inr i)) A}
    (rel : (P.step (.inr i)).Across 0 (Gauge.matrix src) (Gauge.matrix dst))
    (act : s'.x.before (.inr i) * src = s.x.before (.inr i)) :
    s'.tail i * (dst ()).val = s.tail i := by
  have h : (P.step (.inr i)).shrink 0 () * (dst ()).val =
      (src ()).val * (P.step (.inr i)).shrink 0 () :=
    congrFun rel.1 ()
  rw [tail, mul_assoc, h, tail, ← act, ← mul_assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Stave
