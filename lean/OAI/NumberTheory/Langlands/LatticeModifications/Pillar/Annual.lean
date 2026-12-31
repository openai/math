module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Road
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Duplex

/-!
# Wage economics at a station

An `Annual` assigns positive plates in an orchard. Widths are real
shapes, evaluated on marks by the actual temper; the plate specification
does not depend on their choice. One optional additive parameter
(the "aperture") can affect shape, activation and plate. In the peak
application, aperture even includes an outer-index sequence.

Earning at aperture increment j, fee increment b:
a spigot on a token word acting on all prices, obtaining prescribed
prices as horizontal costs.

Voucher: earning a fee and able to raise on an orchard road,
at the expense of changing multipliers, retaining exact,
pointwise price dominance. This criterion enables Koszul use with
mixed carriers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Supply Filter
open scoped Ac

variable {I σ : Type} {M : Machine I}

/-- Economic data. -/
structure Annual (s : Station I) (p : Lamps M) (O : Orchard σ)
    (H : Type) [AddCommGroup H] where
  shape : ((s.F → ℝ) × H) →+ (σ → ℝ)
  active : H → Prop
  plate : H → O.Fee → Plate p
  W : ℝ
  rate : ℝ
  lit (i : I) : (p i).Lit

namespace Annual
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {H : Type} [AddCommGroup H]
variable (q : Annual s p O H)

def lo (h : H) (a : O.Fee) := q.plate h (addC a q.W)

def z (h : H) (A : I → Tokens) :=
  q.shape (s.temper (fun i => (A i).width), h)

def Zone (u : s.F → ℝ) (h : H) :=
  q.active h ∧ O.wide (q.shape (u,h))

def VQual (h : H) (A : I → Tokens) :=
  q.active h ∧ O.wide (q.z h A)

/-- Ordinary shelf marker. -/
structure Post (h : H) (A : I → Tokens) (m : I → Marker) : Prop where
  ok : q.VQual h A
  mark : ∃ x, OrdMark s x A m

def cash (m : I → Marker) : Cash s.U where
  unit i := (costCash s p m).unit i * (if 0 < q.rate then q.rate else 1)
  pos := (costCash s p m).pos.mono fun i hi => mul_pos hi (by split; assumption; exact one_pos)

abbrev G (i : I) := (q.lit i).palet
abbrev shop (i : I) := (q.lit i).studio
abbrev wire (A : I → Tokens) : Wire q.shop := fun i => M.V i (A i)
def shelf (h : H) (A : I → Tokens) (a : O.Fee) (i : I) :=
  (q.plate h a).cut i (A i)

/-- Priced inclusion. -/
def Incl (m : I → Marker) {V : Battery M}
    (F L : ∀ i, (p i).Cut (V i)) :=
  (q.cash m).pays (fun i => @drop (q.shop i) _ (F i) (L i)) 0

def Goes (A : I → Tokens) (m : I → Marker) (P Q : Plate p) :=
  q.Incl m (fun i => P.cut i (A i)) (fun i => Q.cut i (A i))

def Later (s : Station I) (A Y B : I → Tokens) (m : I → Marker) :=
  Fits s A m Y ∧ ∀ᶠ i in s.U.f, B i = A i ∪ Y i

section
variable (h : H) (A : I → Tokens) (m : I → Marker)

structure Stocked : Prop where
  shelf : Shelved q.shop (O.native.yard ⊤ ⊤) (q.cash m) (q.z h A) (q.shelf h A)
  free (a) : O.Valid a → ∀ᶠ i in s.U.f, (p i).Free (q.shelf h A a i)
  kill (a) : O.Valid a → q.Goes A m ((q.plate h a).push p.τ) (q.lo h a)

end

structure Valid : Prop where
  window : 0 < q.W
  rate : 0 < q.rate
  stock : ∀ h A m, q.Post h A m → q.Stocked h A m
  funds {h j A m Y k B} :
    q.Post h A m → q.Post j Y k → q.Post (h+j) B m →
    Later s A Y B m → ∀ a b, O.Valid a → O.Valid b →
      q.Incl m (fun i =>
        (q.plate h a).product (q.plate j b) i (A i) (Y i) (B i))
        (q.shelf (h+j) B (a+b))

section
variable {Y : I → Tokens} (x : Button M Y) (j : H) (b : O.Fee)
    (h : H) (A B : I → Tokens) (m : I → Marker)

/-- Horizontal price against a coupon. -/
def cost (a c : O.Fee) (i : I) :=
  (q.G i).fee (x i) (q.shelf h A a i)
    ((M.book i).mul (A i) (Y i) (B i)) (q.shelf (h+j) B c i)

structure Clears : Prop where
  carry (a) : O.Valid a → O.Valid (a+b) →
    (q.cash m).pays (q.cost x j h A B a (a+b)) 0
  mono (a) : O.Live (q.z h A) a → O.Live (q.z (h+j) B) (a+b) →
    ∀ w : ℝ, 0 < w →
      (q.cash m).min (w * O.gross (q.z h A)) (q.cost x j h A B a (addC (a+b) w))

structure Earns : Prop where
  rank : ∀ᶠ i in s.U.f, (M.bench i).rank (x i).carrier = 1
  clears : ∀ h A B m, q.Post h A m → q.Post (h+j) B m → Later s A Y B m →
    q.Clears x j b h A B m

/-- Stronger assay, also reflects membership. -/
def Detects : Prop :=
  ∀ h A B m, q.Post h A m → q.Post (h+j) B m → Later s A Y B m →
    ∀ a, O.Valid a → O.Valid (a+b) →
      q.Incl m
        (fun i =>
          (q.G i).comap (Palet.plug (x i).val ((M.book i).mul (A i) (Y i) (B i)))
            ((q.G i).wr (q.shelf (h+j) B (a+b) i) _))
        (fun i => (q.G i).wr (q.shelf h A a i) (x i).carrier)

def Beats (y : Button M Y) := ∀ᶠ i in s.U.f, (q.G i).Beats (x i) (y i)

end

variable {ρ : Type} {P : Orchard ρ}

/-- Authorized axis on an orchard road. Includes perturbation test.
Road validity for tiling, width-fit of step, etc. are separate conditions.
-/
structure Voucher {Y : I → Tokens} (x : Button M Y) (R : P.Road O)
    (j : H) (δ : ρ → ℝ) (b : P.Fee) : Prop where
  earns : q.Earns x j (R.pull b)
  raises (c : P.Fee) : P.Live δ c → b ≤ c →
    ∃ y, q.Beats x y ∧ q.Earns y j (R.pull c)

/-- Stronger voucher, including the detecting test. -/
structure License {Y : I → Tokens} (x : Button M Y) (R : P.Road O)
    (j : H) (δ : ρ → ℝ) (b : P.Fee) : Prop where
  earns : q.Earns x j (R.pull b)
  detects : q.Detects x j (R.pull b)
  raises (c : P.Fee) : P.Live δ c → b ≤ c →
    ∃ y, q.Beats x y ∧ q.Earns y j (R.pull c) ∧ q.Detects y j (R.pull c)

/-! ### Unary (no aperture: take h=0) -/

def ink (w : Qty) := q.shape (s.here w,0)

/-- Live for all white widths; strips unrestricted; origin full. -/
structure Whole : Prop where
  debit : ¬ O.credit
  continuous : Continuous fun u => q.shape (u,0)
  awake : q.active 0
  extensive (w) : s.F.White w → O.Live (q.ink w) 0
  white {A m w} : Mark s w A m → O.Live (q.z 0 A) 0
  start {A m} : q.Post 0 A m → q.Goes A m ⊤ (q.plate 0 0)
  low {A m} : q.Post 0 A m → ∀ a, O.Valid a →
    q.Goes A m (q.lo 0 a) ((q.plate 0 a).push p.τ)
  even {A m} : q.Post 0 A m → ∀ a, O.Valid a → ∀ w, 0 < w →
    (q.cash m).pays (fun i =>
      @drop (q.shop i) _ (q.shelf 0 A a i) (q.shelf 0 A (addC a w) i))
      (w * O.gross (q.z 0 A))

def Promotes :=
  ∀ w : Qty, s.F.White w → ∀ Y, Steps s w Y → ∀ b, O.Live (q.ink w) b →
    ∃ x : Button M Y, q.License x O.native 0 (q.ink w) b

end Annual
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
