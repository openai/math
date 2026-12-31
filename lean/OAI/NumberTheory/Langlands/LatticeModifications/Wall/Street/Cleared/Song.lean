module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Stave

/-!
# The boundary register generates a stave
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

namespace Cleared
variable (h : Cleared a z x)

abbrev forehead (b : a.Block) : Mat n A :=
  h.rim b.val.factor (b.val.vertex 0) (a.boundary_start b.prop)

def song (f : A →+* B) (seed : Gauge n E B) : Stave P a B where
  x := VertexData.map f x
  brow b := seed b.val.factor * send f (h.forehead b)

lemma map_song (f : A →+* B) (g : B →+* C) (s : Gauge n E B) :
    Stave.map g (h.song f s) = h.song (g.comp f) (Gauge.map g s) := by
  refine Stave.ext rfl (funext fun b => ?_)
  change send g (_ * _) = _
  rw [map_mul]
  rfl

lemma move_song (f : A →+* B) {x' : P.VertexData B}
    (h' : Cleared a y x') (hz : f z = y) (hx : VertexData.map f x = x')
    (g : B →+* C) (s : Gauge n E C) :
    h.song (g.comp f) s = h'.song g s := by
  subst x'
  refine Stave.ext rfl (funext fun b => ?_)
  simp only [song, forehead, send_comp, h.move_rim _ _ _ _ h' hz rfl]

lemma song_act_seed (f : A →+* B) (s t : Gauge n E B) (b : a.Block) (v) :
    (h.song f (s*t)).leaf b v = (s b.val.factor).val * (h.song f t).leaf b v := by
  simp [Stave.leaf, song, mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
