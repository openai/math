module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.AG.Cup.Probe

/-!
# Nominal calculation interface

After pulling an equivariant family based in trim along the raw bridge,
the raw cup of its pulled-back data agrees with a non-equivariant
Chow intersection on trim integrated via the arena. The port condition
is needed only on the raw family (not on trim).
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

variable [ChartChow R.k] [Good (pt R.k)]
open GD

def trimProbe (m : ℕ) : Cup.Probe (S.trim m) :=
  fun _ => Algebra.linearMap ℚ ℝ ∘ₗ S.trimIntegral m ∘ₗ ECy.eval (𝟙 _)

variable [ChartedAPI R.k] [ChartChowAPI R.k] [ChernAPI R.k]

class Nominal : Prop where
  formula {m l : ℕ} [NeZero l] (h : S.Fits m l)
      {X Y : Space R.k} {G : GD X} {H : GD Y} {n n' : ℤ}
      {f : X ⟶ S.trim m} {p : Y ⟶ S.atlas l} {u : Y ⟶ X}
      (sq : IsPullback p u (S.bridge h) f)
      {F : G.Map (S.street m) f} {P : H.Map (S.gd l) p}
      (hx : Charted X) (d : DimLE X n) (hf : PQPProper f)
      (cx : Cup.Cart F) (cy : Cup.Cart P) (U : H.Map G u)
      (e : P.arr ≫ (S.bridgeMap h).arr = U.arr ≫ F.arr)
      (ls : List G.lineR) (port : ∀ x ∈ ls, linePull U x ∈ Cup.port H)
      (hn : n = R.jetDimens m + (ls.length : ℤ))
      (hn' : n' = S.overhead l + ls.length)
      (z : ECy X n) :
      (S.rawDegree l).cup.app H p (ls.map (linePull U))
        (ECy.cap ((S.bridgeOp h).base sq) n' z) =
        Cup.Probe.hits (Cup.Probe.pull f (S.trimProbe m)) ls n z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
