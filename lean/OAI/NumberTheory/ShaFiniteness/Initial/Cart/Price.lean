module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Tuple
public import OAI.NumberTheory.EllipticRank.Rebase.Result

/-!
# The rectangular branch price requirement

A strengthening of PricePage in one standard arity. The number of columns
can be fixed after choosing all standard number-field parameters, before cooling.
At the end we use this with the projectors onto individual branches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open SaleRow

variable {plain : Bool} {n : ℕ}

namespace Plates
variable (z : Plates plain)

def column (s : Slot) (x : ℝˢ) (A : z.branch) : z.V x ⟶ₕ z.X s :=
  -((z.br s A).comp (z.ev s x))

def rowN (s : Slot) (x y : ℝˢ) (A : Fin (n+1) → z.branch) :
    tuple n (z.V x) ×ₕ z.V y ⟶ₕ z.X s :=
  (stripe (fun i => z.column s x (A i))).copair (z.ev s y)

def MMN (s : Slot) (x y : ℝˢ) (A : Fin (n+1) → z.branch) :
    z.C.Zone (Knobs.prod (cord z.w n) z.w) :=
  (z.rowN s x y A).ker.zone

end Plates

open ScaleSeq

def MeshSaleN (z : Plates plain) (n : ℕ) (q : QuoteSheet) : Prop :=
  ∀ (j : q.J), let c : Quote := q.ask j
    z.Wide c.x → z.Wide c.y → ∀ A : Fin (n+1) → z.branch, (∀ i, z.Buys c (A i)) →
    (z.height (z.MMN c.s c.x c.y A) / z.unit).val ≤ₐ[Slack 600000000] z.limit c

/-- Rectangular price for costless integral projectors (or similar columns),
on slots of appreciable mass at final scale. -/
def PriceN (z : Plates true) (n : ℕ) : Prop :=
  ∀ {s x y} (A : Fin (n+1) → z.branch), z.Live s → (1 ≼ₐ[z.G.v] s.mu) →
    z.Wide x → z.Wide y →
    z.Dyad s → (∀ i, z.OkB (A i)) → (∀ i, z.htB (A i) ≤ 0) →
    (x + z.logSize z.bookingNum ≤ₐ[z.sharp.v] y) →
    z.height (z.MMN s x y (fun i => z.booked (A i))) ≤ z.G.res (y*s.nu + z.K0*s.self)

end OAI.NumberTheory.RankCircuits.Square
