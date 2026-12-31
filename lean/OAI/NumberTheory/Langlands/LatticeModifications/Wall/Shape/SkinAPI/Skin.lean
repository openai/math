module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.AG.VReal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.AG.Cup.API

/-!
# Calibration through a not necessarily perfect stage: interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.CategoryTheory AG AG.Space GD

variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]


variable [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k]

/-- Variant of `exhibit` with input proper map not necessarily perfected.
      Y' -v→ Y →  X → Z
             ↓    ↓   ↓
             Raw→Trim→Arena
`Y'` is e.g. the perfection of `Y`. Need the equivariant structure on `Y'`, not `Y`. -/
class SkinAPI : Prop where
  cup {m l : ℕ} [NeZero l] (h : S.Fits m l)
      {Z X Y Y' : Space R.k} {f : Z ⟶ S.arena}
      {w : X ⟶ Z} {g : X ⟶ S.trim m} (sq : IsPullback g w (S.leave m) f)
      {u : Y ⟶ X} {p : Y ⟶ S.atlas l} (s : IsPullback p u (S.bridge h) g)
      {v : Y' ⟶ Y} (hv : PerfectEquiv R.p v) (cy : PerfectQP Y')
      {d : ℤ} (hd : DimLE Z d) (hf : BProper f)
      {G : GD X} {H : GD Y'} {u' : Y' ⟶ X} {p' : Y' ⟶ S.atlas l}
      {F : G.Map (S.street m) g} {P : H.Map (S.gd l) p'}
      (cF : Cup.Cart F) (cP : Cup.Cart P)
      (U : H.Map G u')
      (evp : v ≫ p = p') (evu : v ≫ u = u')
      (e : P.arr ≫ (S.bridgeMap h).arr = U.arr ≫ F.arr)
      (ls : List G.lineR)
      (hlen : (ls.length : ℤ) = d)
      (port : ∀ x ∈ ls, linePull U x ∈ Cup.port H)
      (b : RA Z) (hb : (ls.map G.stain).prod = RA.pull w b)
      (α : Op f) (ha : α.HasDegree (S.dim - d))
      {n : ℤ} (hn : n = S.overhead l + d) (y : ECy Y' n)
      (hy : ∀ [Good (S.atlas l)], push v (ECy.eval (𝟙 _) y) =
        (α.base (s.paste_vert sq).flip).eval ((S.atlasOp l).eval (ptClass _))) :
      (S.rawDegree l).cup.app H p' (ls.map (linePull U)) y =
        RA.area S.arenaOrient (RA.integral α b)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
