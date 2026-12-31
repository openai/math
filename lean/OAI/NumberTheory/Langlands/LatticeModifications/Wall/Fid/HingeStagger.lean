module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.AG.Cup.Tally

/-!
# Compatibility with level increase

As a supplement to reading the claims as cylindrical.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O O' : Layer S}

/-- Row-for-row identification over a map of skiffs. -/
def Tracks {M : Farm O} {M' : Farm O'} (f : M'.Map M)
    (c : M.Crop) (c' : M'.Crop) : Prop :=
  ∃ e : c'.ι ≃ c.ι, ∀ i,
    ptMap f.map (c'.row i).center = (c.row (e i)).center ∧
    (∀ w, (c'.row i).eval (f.transplant.fee w) = (c.row (e i)).eval w) ∧
    (∀ ls, c'.mass (ls.map (EPicR.pull f.special.gdMap)) i = c.mass ls (e i))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

structure Stagger (S : Shape R) : Prop where
  raw {l l' : ℕ} [NeZero l] [NeZero l'] (h : (l : ℕ∞) ≤ l')
    {X X' : Space R.k} {H : GD X} {H' : GD X'}
    {f : X ⟶ S.atlas l} {f' : X' ⟶ S.atlas l'} {u : X' ⟶ X}
    {n n' : ℤ} {ls : List H.lineR}
    (s : IsPullback f' u (S.forget h) f)
    (U : H'.Map H u)
    (t : Cup.Ticket (S.gd l) (S.overhead l) n H f ls)
    (t' : Cup.Stage (S.gd l') H' f')
    (hn : n - n' = S.overhead l - S.overhead l')
    (z : ECy X n) :
    (S.rawDegree l').cup.app H' f' (ls.map (EPicR.pull U))
      (ECy.cap ((S.forgetOp h).base s) n' z) =
        (S.rawDegree l).cup.app H f ls z
  pier {l l' : ℕ} [NeZero l] [NeZero l'] (h : (l : ℕ∞) ≤ l')
    {P : Payload R.k} (hp : P.Valid)
    {Y : P.Pier S l} {Y' : P.Pier S l'} (hy : Y.Valid) (hy' : Y'.Valid)
    {u : Y'.space ⟶ Y.space} (s : IsPullback Y'.base u (S.forget h) Y.base)
    (e : u ≫ Y.view = Y'.view) :
    ECy.cap ((S.forgetOp h).base s) _ Y.water = Y'.water
  screen {O O' : Layer S} [NeZero O.level] [NeZero O'.level]
    (ho : O.Valid) (ho' : O'.Valid)
    (p : O'.Map O) (a : IsPullback O'.spBase p.sp (S.forget p.le) O.spBase)
    {D : Setting R} {r : Reading D O} {r' : Reading D O'}
    (hr : p.Reads r' r) {ν} (hν : D.Balanced ν)
    {X X' : Space R.k} {H : GD X} {H' : GD X'}
    {f : X ⟶ O.sp} {f' : X' ⟶ O'.sp} {u : X' ⟶ X}
    {n n' : ℤ} {ls : List H.lineR}
    (s : IsPullback f' u p.sp f)
    (U : H'.Map H u)
    (t : Cup.Ticket O.spAct.gd (S.overhead O.level) n H f ls)
    (t' : Cup.Stage O'.spAct.gd H' f')
    (hn : n - n' = S.overhead O.level - S.overhead O'.level)
    (z : ECy X n) :
    (r'.rate ν).cup.app H' f' (ls.map (EPicR.pull U))
      (ECy.cap ((S.forgetOp p.le).base (s.paste_horiz a)) n' z) =
        (r.rate ν).cup.app H f ls z
  crop {O O' : Layer S} {M : Farm O} {M' : Farm O'} {P : Payload R.k}
    {W : M.Skiff P} {W' : M'.Skiff P} (h : W.Valid) (h' : W'.Valid)
    (f : M'.Map M)
    (base : f.map ≫ W.base = W'.base ≫ f.layer.map)
    (view : f.map ≫ W.view = W'.view) (he : f.layer.e = 1)
    (sq : IsPullback M'.special.base f.special.map (S.forget f.layer.le) M.special.base)
    {D : Setting R} {r : Reading D O} {r' : Reading D O'}
    (hr : f.layer.Reads r' r) {ν} (hν : D.Balanced ν) :
    Tracks f (W.revenue (r.rate ν)) (W'.revenue (r'.rate ν))
  wet {O O' : Layer S} [NeZero O.level] [NeZero O'.level]
    (h : (O.level : ℕ∞) ≤ O'.level)
    {σ : Type} [Finite σ] {d : ℕ} {Y : Deck O σ} {Y' : Deck O' σ}
    (hy : Y.Firm d) (hy' : Y'.Firm d)
    (f : Y'.space ⟶ Y.space) (t : f ≫ Y.t = Y'.t) (v : f ≫ Y.vec = Y'.vec)
    (a : IsPullback (Y'.map ≫ O'.base) f (S.forget h) (Y.map ≫ O.base))
    (g : Y'.special.space ⟶ Y.special.space)
    (b : IsPullback Y'.spIncl g f Y.spIncl)
    {s : Y.special.gd.Pixel} {s' : Y'.special.gd.Pixel}
    (u : s'.space ⟶ s.space) (c : IsPullback s'.inc u g s.inc)
    {z : ECy s.space (S.overhead O.level + d)} {z' : ECy s'.space (S.overhead O'.level + d)}
    (hz : Y.Wet s z) (hz' : Y'.Wet s' z') :
    ECy.cap ((S.forgetOp h).base (c.paste_horiz (b.paste_horiz a))) _ z = z'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
