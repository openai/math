module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stocking
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette

/-!
# A vertical Sleeve earns at one slot
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

def Seat.arm (x y : Pod S M) : Bool → Pod S M
 | false => x
 | true => y

/-- The pose (active label only); X and Y are always left and
right widths respectively. -/
def Seat.pose (x y : Pod S M) (b : Bool) (X Y : Qty) : (arm x y b).P.Yaw → Seat x y :=
  match b with
  | false => fun a => ⟨X,Y,a,0⟩
  | true => fun a => ⟨X,Y,0,a⟩

variable {H : Heart} {K : Type} (B : Bourse x y H K) (p : Duo x y v) (P : High v)

/-- A vertical price ray through an active slot,
with earned identity tapes and two-sided income. -/
structure Rod (h d z : ℚ) (q : ℚ → Seat x y) (A : Batch M.N) (r : ℚ → ℝ) : Prop where
  opened {u} : Room d z u → ((q u).bracket A).Open p h
  down {u t} : Room d z u → 0 ≤ t → t ≤ u →
    B.Earns p P h ((q u).bracket A) ((q t).bracket A) (Tape.id M A)
  knit : Knit (X := fun u => (B.delta h).obj ((q u).bracket A)) (len _)
    (fun _ _ => (B.delta h).map (Tape.id M A)) d z r
