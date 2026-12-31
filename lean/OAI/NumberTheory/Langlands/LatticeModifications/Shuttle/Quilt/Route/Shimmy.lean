module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Route.Routing

/-!
# Route permutations for winter receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

namespace Route

variable (U v) {x y z x' y' z' : Post M}

def shimmy (x y z : Post M) :
    Route U v ((x.mul y).mul z) ((x.mul z).mul y) :=
  (join U v ..).seq (((braid U v ..).wl _).seq (join U v ..).symm)

lemma shimmy₁ (f : Link v x x') (y z) :
    Trace (shimmy U v x y z) (shimmy U v x' y z)
      ((f.wr y).wr z) ((f.wr z).wr y) :=
  (join₁ U v ..).seq ((wl_trace ..).seq (join₁ U v ..).symm)

lemma shimmy₂ (x) (f : Link v y y') (z) :
    Trace (shimmy U v x y z) (shimmy U v x y' z)
      ((f.wl x).wr z) (f.wl (x.mul z)) :=
  (join₂ U v ..).seq (((braid₁ U v ..).wl _).seq (join₃ U v ..).symm)

lemma shimmy₃ (x y) (f : Link v z z') :
    Trace (shimmy U v x y z) (shimmy U v x y z')
      (f.wl (x.mul y)) ((f.wl x).wr y) :=
  (join₃ U v ..).seq (((braid₂ U v ..).wl _).seq (join₂ U v ..).symm)

def curl (x y z : Post M) :
    Route U v (x.mul (y.mul z)) ((z.mul x).mul y) :=
  (join U v ..).symm.seq ((braid U v ..).seq (join U v ..).symm)

lemma curl₁ (f : Link v x x') (y z) :
    Trace (curl U v x y z) (curl U v x' y z)
      (f.wr (y.mul z)) ((f.wl z).wr y) :=
  (join₁ U v ..).symm.seq ((braid₁ U v ..).seq (join₂ U v ..).symm)

lemma curl₂ (x) (f : Link v y y') (z) :
    Trace (curl U v x y z) (curl U v x y' z)
      ((f.wr z).wl x) (f.wl (z.mul x)) :=
  (join₂ U v ..).symm.seq ((braid₁ U v ..).seq (join₃ U v ..).symm)

def whorl (x y z w : Post M) :
    Route U v ((x.mul y).mul (z.mul w)) ((w.mul x).mul (z.mul y)) :=
  (shimmy U v ..).seq (((curl U v ..).wr _).seq (join U v ..))

lemma whorl₁ (f : Link v x x') (y z w) :
    Trace (whorl U v x y z w) (whorl U v x' y z w)
      ((f.wr y).wr (z.mul w)) ((f.wl w).wr (z.mul y)) :=
  (shimmy₁ U v ..).seq (((curl₁ U v ..).wr _).seq (join₁ U v ..))

lemma whorl₂ (x) (f : Link v y y') (z w) :
    Trace (whorl U v x y z w) (whorl U v x y' z w)
      ((f.wl x).wr (z.mul w)) ((f.wl z).wl (w.mul x)) :=
  (shimmy₂ U v ..).seq ((wr_trace ..).seq (join₃ U v ..))

lemma whorl₃ (x y) (f : Link v z z') (w) :
    Trace (whorl U v x y z w) (whorl U v x y z' w)
      ((f.wr w).wl (x.mul y)) ((f.wr y).wl (w.mul x)) :=
  (shimmy₃ U v ..).seq (((curl₂ U v ..).wr _).seq (join₂ U v ..))

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
