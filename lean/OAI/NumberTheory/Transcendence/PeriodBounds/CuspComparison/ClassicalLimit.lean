module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.BottomRays
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ShiftedGrids


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

namespace Lamp
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates GateCosts Filter
open scoped Alphabet NNReal MatrixGroups

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  [F.Admit Bool] (l : Level) [Alphabet l.S] [Alphabet l.A]

abbrev carton : Reel F.sea.Reg :=
  (F.old l.S ◇ F.fresh Bool) ◇ F.old l.A

abbrev box := F.room (carton F l)

/-- Constant spectators. -/
def shelve (a : F.A l.S) : box F l :=
  (F.R.embed a ⊠ F.tile Bool 1 1) ⊠ F.beam l.A 0

def shuffle (e : Equiv.Perm l.S) : carton F l ⇝ carton F l :=
  (F.oldMap e ⨷ idG) ⨷ idG

def transport : Equiv.Perm l.S →* (box F l ≃ᵢ box F l) := by
  classical
  exact Classical.epsilon (fun t => ∀ e x, t e x = run (shuffle F l e) x)

structure IsometricDigitMaps : Prop where
  isometry : Isometry (shelve F l)
  w : WMap (shelve F l)
  transport_eq (e x) : transport F l e x = run (shuffle F l e) x
  shelf (e a) : transport F l e (shelve F l a) = shelve F l (run e a)
  wet (e) : WMap (transport F l e)

def depth (j : F.J) : ℝ≥0 := ⟨-F.bottom j, neg_nonneg.mpr (F.bottom_nonpos j)⟩

section
variable (n : ℕ)

abbrev sheet :=
  Dome F.C F.Bin ((F.page n l.S ◇ F.page n Bool) ◇ F.page n l.A)

def litPage (D : ℝ≥0) (q : l.S → l.A) : sheet F l n :=
  (F.meter n q (-D) 0 1 ⊠ F.flask n Bool 1 1) ⊠ F.blank n l.A D

def basePage (D : ℝ≥0) : sheet F l n :=
  (F.flask n l.S (-D) 0 ⊠ F.flask n Bool 1 1) ⊠ F.blank n l.A D

def turn (e : Equiv.Perm l.S) : sheet F l n → sheet F l n :=
  run (X := Dome F.C F.Bin) ((F.mapG n e ⨷ idG) ⨷ idG)

def focus (b : ThetaGates.Frame) :
    Dome F.C F.Bin (F.page n l.GridCoordinate ◇ F.page n l.A) → sheet F l n :=
  run (invG (F.zipG n _ _ ⨟ F.mapG n (l.unpack b)) ⨷ idG)

/-- l.read with offset already reduced mod N. -/
def mark (b : ThetaGates.Frame) (s : l.F → l.A) (z : l.S) : l.A :=
  (l.split b z).2 + s (l.split b z).1

structure FocusLaws : Prop where
  w (b) : WMap (focus F l n b)
  isometry (b) : Isometry (focus F l n b)
  route (γ : SL(2,ℤ)) (b b' x) :
    turn F l n (LPerm _ γ) (focus F l n b x) =
      focus F l n b' (run (F.mapG n (l.faceChange b b' γ) ⨷ idG) x)
  unpack (b) (D : ℝ≥0) (s : l.F → l.A) :
    focus F l n b (F.classic n Bool D s ⊠ F.blank n l.A D) =
      litPage F l n D (mark l b s)
  knot_bound (b) (D : ℝ≥0) (s : l.F → l.A) :
    dist (litPage F l n D (mark l b s)) (basePage F l n D) =
      F.unit n * √(width l.A)
  offset (j) :
    dist (basePage F l n (depth F j)) (((carton F l).obj n).o j) =
      F.unit n * √(2 * width Bool)
  lit (q) :
    F.Paint n (fun j => litPage F l n (depth F j) q)
      (shelve F l (F.A.read q 1))
  pilot :
    F.Paint n (fun j => basePage F l n (depth F j))
      (shelve F l (F.A.anchor _ 0))
  roll {x p} (h : F.Paint n x p) (e) :
    F.Paint n (fun j => turn F l n e (x j)) (transport F l e p)

end

class DigitLimitLaws : Prop where
  digitize [Digit] (l : Level) (i j : ℕ)
      (h : l.N = Digit.val ^ i) (k : l.M = Digit.val ^ j) : Alphabet l.F ∧ Alphabet l.A
  bit [Digit] (F : ThermalInput) [F.Policy] : F.Admit Bool
  infinity (F : ThermalInput) : Tendsto (depth F) F.u atTop
  supplies [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
      [F.Admit Bool] (l : Level) [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] :
      IsometricDigitMaps F l ∧ ∀ n, FocusLaws F l n

end Lamp

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
