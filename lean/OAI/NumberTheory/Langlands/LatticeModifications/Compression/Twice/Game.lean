module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Fireplace
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageBasic

/-!
# Two simultaneous rational trials

Also the double noise input of comp:twice and the two states we'll compare.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

structure Game (s : Job ι B d F C) (H : Geo finiteKit) (D : ALab finiteKit) (w T : ℝ) where
  J : Mark ι B D
  x : State H D.lab
  active : Active w d.ε s.f s.c J T x

namespace Game

variable (g : Game s H D w T)

include g
lemma good : Good H w := g.active.fine.good
lemma time : 0 ≤ T := g.active.fine.nonneg

def Yf := compress s.f g.J T g.x

def Yc := compress s.c g.J T g.x

def guest (m : Match s) := push m.e (g.Yf ⊗ₑ s.Z.thermal H T)

def target : State H s.Guest :=
  warm g.Yc T ⊗ₑ (s.Rst.thermal H T ⊗ₑ 0)

def length := calLen w s.c g.J T g.x

end Game

def actRatio (d : Budget) := (1 + d.L) * d.ε

def actFee (d : Budget) := d.ε +
  (20 * √(actRatio d + √(actRatio d)) + 4 * √(actRatio d))

lemma tiny_actFee : Tiny actFee := by
  have a : Tiny actRatio := tiny_ε.mul_left ((Tame.const 1).add tame_L)
  exact tiny_ε.add (((a.add a.sqrt).sqrt.const_mul 20).add (a.sqrt.const_mul 4))

structure Pair (s : Job ι B d F C) extends Table s where
  a : Catalyst ι B
  change : V ι ≃ₗ[ℝ] V ι
  fx : F → G ι B
  cx : C → G ι B

namespace Pair

variable (p : Pair s) (g : Game s H D w T)

abbrev A := p.a.C.lab
abbrev N := p.fb.noise.lab
abbrev L := p.cb.noise.lab
abbrev More := (p.A.prod p.N).prod p.Extra
abbrev Room := p.More.prod s.Guest

abbrev fs : Stage ι B := ⟨p.a, p.fb⟩
abbrev cs : Stage ι B := ⟨p.a, p.cb⟩
abbrev ft : Trial ι B F := ⟨p.change, p.fx, p.fs⟩
abbrev ct : Trial ι B C := ⟨p.change, p.cx, p.cs⟩
abbrev fm := p.ft.msg s.f
abbrev cm := p.ct.msg s.c
def mark := g.J.push p.change (.refl B)
def xf := p.fs.input p.fm (p.mark g) T g.x
def xc := p.cs.input p.cm (p.mark g) T g.x

structure Fit : Prop where
  models : p.a.Models (p.mark g).J0 (grid (cube ι p.mesh) B)
  f_valid : p.fs.Valid p.fm (p.mark g)
  c_valid : p.cs.Valid p.cm (p.mark g)
  f_full : p.fs.Full s.f.σ
  c_full : p.cs.Full s.c.σ
  f_matches v : ‖(p.fx v).1 - (s.f.m v).1‖ ≤ s.g
  c_matches v : ‖(p.cx v).1 - (s.c.m v).1‖ ≤ s.g
  f_heat :
    dist (chill (p.xf g) T) ((anchor H p.A T ⊗ₑ 0) ⊗ₑ g.Yf)
      ≤ actFee d * T * √w

  c_heat :
    dist (flame (p.xc g) T) ((anchor H p.A T ⊗ₑ anchor H p.L T) ⊗ₑ warm g.Yc T)
      ≤ actFee d * T * √w

lemma mark_valid : (p.mark g).Valid := g.active.fine.mark.push ..

-- Coordinates on the ambient label.
def cat (i : p.Room) : p.A := i.1.1.1
def n (i : p.Room) : p.N := i.1.1.2
def t (i : p.Room) : p.Tix := i.1.2.1
def r (i : p.Room) : p.Rix := i.1.2.2
def wRead (i : p.Room) : C := i.2.1
def rest (i : p.Room) : s.Rst.noise.lab := i.2.2.1
def pad (i : p.Room) : s.P := i.2.2.2
def ell (i : p.Room) : p.N := p.pack (p.rest i, p.t i, p.r i)
def u (i : p.Room) : p.L := p.bridge (p.ell i + p.n i)

-- The three directions.
def aPiece : Piece p.Room p.A :=
  ((Piece.fst ..).comp (.fst ..)).comp (.fst ..)
def nPiece : Piece p.Room p.N :=
  ((Piece.snd ..).comp (.fst ..)).comp (.fst ..)
def wPiece : Piece p.Room C :=
  (Piece.fst ..).comp (.snd ..)

/-- Sheared noise coordinates. -/
def broad : Lab.Gate p.Room (((p.A.prod p.L).prod C).prod (p.N.prod s.P)) where
  toEquiv := {
    toFun i := (((p.cat i, p.u i), p.wRead i), p.n i, p.pad i)
    invFun j :=
      let l := p.pack.symm (p.bridge.symm j.1.1.2 - j.2.1)
      (((j.1.1.1, j.2.1), l.2), j.1.2, l.1, j.2.2)

    left_inv i := by simp [u, ell, rest, t, r]; rfl
    right_inv j := by simp [cat, u, ell, rest, t, r, n, wRead, pad]
  }
  isMap' := trivial

/-- Double noise. We start with coarse thermal on ℓ+n. -/
def X : State H p.Room :=
  push p.broad.symm (p.xc g ⊗ₑ (p.fb.thermal H T ⊗ₑ 0))

lemma tile_X :
    tile id (p.X g) =
      tile (fun i => ((p.cat i, p.u i), p.wRead i)) (p.xc g) *
        (tile p.n (p.fb.thermal H T) * tile p.pad (0 : State H s.P)) :=
  tile_gate p.broad _

def splitStart := heat p.aPiece (p.X g) T
def splitFine := cool p.nPiece (p.splitStart g) T
def splitHot := heat p.wPiece (p.splitStart g) T
def splitCoarse := cool p.nPiece (p.splitHot g) T

def filler (H : Geo finiteKit) (T : ℝ) : State H p.More :=
  (anchor H p.A T ⊗ₑ 0) ⊗ₑ (anchor H p.Tix T ⊗ₑ 0)

def lift (T : ℝ) (y : State H s.Guest) : State H p.Room := p.filler H T ⊗ₑ y

omit [AddCommGroup B] in
lemma tile_lift (y : State H s.Guest) :
    tile id (p.lift T y) =
      (tile p.cat (anchor H _ T) * tile p.n (0 : State H p.N)) *
      (tile p.t (anchor H _ T) * tile p.r (0 : State H p.Rix)) *
      tile (fun i => i.2) y := rfl

end Pair
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
