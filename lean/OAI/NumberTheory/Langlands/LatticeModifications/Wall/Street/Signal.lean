module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Solid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Shift

/-!
# Fields of flags through variably deep marks
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

abbrev frequency (c : S.Center) (M : Model O T) (x : M.space A) : A :=
  T.eval (M.param.val x) c.peg

abbrev Sound (M : Model O T) (x : M.space A) (y : S.atlas ⊤ A) :=
  (S.forget le_top).app y = (M.map ≫ O.base).app x

structure Medium (c : S.Center) (M : Model O T) (u : EStamp M.gd) (k : ℕ) : Prop where
  pos : 0 < k
  solid : T.Solid
  high : k + k ≤ O.level
  cap : Clip.Cap M.param u k
  clear {A : R.Alg} [PerfectRing A R.p]
    (x : M.space A) (d : Dock R.p A) (hr : u.ideal.val x ≤ Ideal.span {d.r})
    (y : S.atlas ⊤ A) (hy : Sound M x y) :
    Cleared c.a (d.bar (frequency c M x)) (d.part c.i y)

abbrev Beam (M : Model O T) (u : EStamp M.gd) (k : ℕ) :=
  ∀ {A : R.Alg} [PerfectRing A R.p] (x : M.space A), u.ideal.val x = ⊥ → Door R k A

structure Radio (c : S.Center) (M : Model O T) (u : EStamp M.gd) (k : ℕ) where
  medium : Medium c M u k
  send : Beam M u k
  naturality {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]
    (x : M.space A) (f : A ⟶ B) (h h') :
    (Door ..).map f (send x h) = send (M.space.map f x) h'
  postLaw {A : R.Alg} [PerfectRing A R.p]
    (a : M.gd.arr A) (h h' le) :
    send (M.gd.tgt.app a) h' * post c.i le a.actor = send (M.gd.src.app a) h
  fire {A : R.Alg} [PerfectRing A R.p] (x : M.space A) (h)
    (y : S.atlas ⊤ A) (hy : Sound M x y) (cl : ClearStd c.a y) :
    flashes R k A (send x h) * cl.draft k = send x h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
