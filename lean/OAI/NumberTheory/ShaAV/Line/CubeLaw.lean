module
public import OAI.NumberTheory.ShaAV.Line.Product

/-!
# Seesaw and theorem of the cube: interface

The proof `cubeLaw` is in `ShaAV.Line.Cube`.
-/

public section

namespace SAV.PV

class CubeLaw : Prop where
  /-- Triviality of the restrictions to `X` is a closed condition on `Y`. -/
  isClosed_triv {X Y : PV} (L : (X.prod Y).Line) (hX : X.Irred) :
    Y.IsClosed {y | X.cls (X.pull (X.prod Y) (fun x => (x, y)) L) = 1}
  /-- Seesaw. -/
  seesaw {X Y : PV} (L : (X.prod Y).Line) (hX : X.Irred) (x₀ : X)
      (h : ∀ y, X.cls (X.pull (X.prod Y) (fun x => (x, y)) L) = 1)
      (h₀ : Y.cls (Y.pull (X.prod Y) (fun y => (x₀, y)) L) = 1) :
    (X.prod Y).cls L = 1
  /-- Triviality on three faces implies triviality. -/
  cube {X Y Z : PV} (L : (X.prod (Y.prod Z)).Line)
      (hX : X.Irred) (hY : Y.Irred) (hZ : Z.Irred) (x₀ : X) (y₀ : Y) (z₀ : Z)
      (hx : (Y.prod Z).cls
        ((Y.prod Z).pull (X.prod (Y.prod Z)) (fun q => (x₀, q)) L) = 1)
      (hy : (X.prod Z).cls
        ((X.prod Z).pull (X.prod (Y.prod Z)) (fun q => (q.1, y₀, q.2)) L) = 1)
      (hz : (X.prod Y).cls
        ((X.prod Y).pull (X.prod (Y.prod Z)) (fun q => (q.1, q.2, z₀)) L) = 1) :
    (X.prod (Y.prod Z)).cls L = 1

export CubeLaw (isClosed_triv seesaw cube)

end SAV.PV
