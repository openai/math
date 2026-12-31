module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs

/-!
# Paycheck for horizontal appointments

One slot through an ordinary station. Test horizontal KH wages with yaw-rescaled
VP challengers, after shortening to a VP payment window. Inputs on both sides:
all records as passive **raw** columns (coupon ranges); clips in the gear of a VP
period. No signed wages here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

open Filter PIT Supply
open scoped Ac Topology

variable {I : Type} {s : Station I} {M : Machine I}


/-- A KH chip of width x payable at yaw c. -/
structure Chip (s : Station I) (b : ℕ) (x : Qty) (c : ℚ) (A : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F A
  spare : RoleSpare s.U A
  plain : ∀ᶠ i in s.U.f, (A i).Plain
  width : ∀ᶠ i in s.U.f, (A i).width = x
  struck : 0 < c → ∀ᶠ i in s.U.f, XP.Struck s.F (s.K i) b (A i)

/-- A KH raw pledge starts from earnings on ordinary marks and on chips. -/
def Claim (s : Station I) (b : ℕ) (x : Qty) (c : ℚ) (A : I → Tokens) :=
  (∃ m, OrdMark s x A m) ∨ Chip s b x c A

/-- Standard narrow lamps (e.g. Armor lamps). -/
structure Narrow {B : Bench} (p : Lamp B) : Prop where
  good : p.Good
  power : Nonempty p.eye.Power
  zero : p.τ = 0
  factor : p.factor = 1

/-- Yearly raw KH awards (the source can be word-dependent and larger,
and the award needn't be given in any canonical form). -/
structure Award (M : Machine I) where
  X (i : I) (y : ℚ) (A : Tokens) : M.N i
  f (i : I) (y : ℚ) (A : Tokens) : Mor (X i y A) (M.V i A)

namespace Award
variable (g : Award M)

def plate (p : Lamps M) (y : ℚ) : Plate p :=
  fun i A => ((p i).eval.map (g.f i y A)).range

/-- In the gear. -/
def panel {p : Lamps M} (h : Holders p) (y : ℚ) : h.Panel :=
  fun i A => ((h i).c.ev.map (g.f i y A)).range

def pair (i : I) (y z : ℚ) (A B C : Tokens) :
    Mor (g.X i y A ⊗ₒ g.X i z B) (M.V i C) :=
  (g.f i y A ⊗ₐ g.f i z B) ≫ₐ (M.book i).mul A B C

/-- Ask at the short width used to compare against a VP challenger.
Only `E=tUnit` (allowing `Rated` with an additional cylinder). -/
def Rated (p : Lamps M) (i : I) (y : ℚ) (A : Tokens) (x : Spigot (M.V i A)) :=
  ∀ l : (p i).Lit,
    l.palet.Rated (tUnit _) ((g.plate p y).wr i A (tUnit _)) x

end Award

section

variable (s) {p : Lamps M} (b : ℕ) (punch : XP.Brand M)
  (a : ℚ) (g : Award M) (r : Qty → ℚ → ℝ)

/-- Requirements at the target width. KH earns mixed products between
a marked word (base) and a claim (increment), and its prices there are
known. Steps are issued through awards. -/
structure Target (D : Duplex p ℚ) : Prop where
  face : s.F.Nonempty
  pad : s.pad = 0
  trim : s.trim = RoleSpare s.U
  narrow : ∀ᶠ i in s.U.f, Narrow (p i)
  flat : XP.Flat s a D
  mints : XP.Mints s punch
  post {x y A} : XP.Live s.F a x y → Chip s b x y A →
    ∀ᶠ i in s.U.f, ∀ v, punch i y (A i) v → ∃ u, Spigot.post u (g.f i y (A i)) = v
  alike {x y A m} : XP.Live s.F a x y → OrdMark s x A m →
    ∀ᶠ i in s.U.f, (D.hi y).cut i (A i) = (g.plate p y).cut i (A i)
  cont (x) : Continuous (r x)
  price {x y A m} : XP.Live s.F a x y → OrdMark s x A m →
    Tendsto (fun i => (len _).rk ((p i).eval.map (g.f i y (A i))) / s.unit m i)
      s.U.f (𝓝 (r x y))
  anti {x y z} : XP.Live s.F a x y → XP.Live s.F a x z → y ≤ z →
    OrdLE s x (g.plate p z) (g.plate p y)
  mix {x y A m u z B} : XP.Live s.F a x y → OrdMark s x A m →
    XP.Live s.F a u z → Claim s b u z B → Fits s A m B →
    Ble s p m
      (fun i => ((p i).eval.map (g.pair i y z (A i) (B i) (A i ∪ B i))).range)
      (fun i => (g.plate p (y+z)).cut i (A i ∪ B i))

end

section

variable {p : Lamps M} {h : Holders p} {σ : Type}
  {O : Pillar.Orchard σ} (q : Custodian.Period s h O) (fee : ℚ →+ O.Fee)

/-- Floor at one payment width in the gear. -/
def deep (h : Holders p) : h.Panel :=
  fun i _ => (tau (h i).width _).range

set_option backward.isDefEq.respectTransparency.types false in
structure Clip (a δ : ℚ) (g : Award M) (x : Qty) (A : I → Tokens) : Prop where
  inc {y} : XP.Live s.F a x y →
    (q.coin A).Light ((g.panel h y).on A) ((q.panel (fee y)).on A)
  slide {y} : XP.Live s.F a x y → XP.Live s.F a x (y+δ) →
    (q.coin A).Light ((q.panel (fee (y+δ))).on A) ((g.panel h y ⊔ deep h).on A)
  floor {y} : XP.Live s.F a x y → XP.Live s.F a x (y+δ) →
    (q.coin A).Light
      ((q.panel (fee (y+δ)) ⊓ deep h).on A)
      (fun i => (tau (h i).width _).push ((q.panel (fee y)).on A i))

end

section

variable (s) (p₀ : Lamps M) (b : ℕ) (punch : XP.Brand M)
  (d : ℕ) (a : ℚ) (g : Award M) (r : Qty → ℚ → ℝ)

/-- KH sponsor for yaw step δ and aperture a (larger than nominal).
`p₀`: target lamps. `n`: narrow lamps at the shortened width.
`q`: VP payer at that width (on wide lamps `p`). -/
structure Sponsor (δ : ℚ) (X : Finset Qty) (n : Lamps M)
    {p : Lamps M} {h : Holders p} {σ : Type} {O : Pillar.Orchard σ}
    (q : Custodian.Period s h O) (fee : ℚ →+ O.Fee) : Prop where
  narrow : ∀ᶠ i in s.U.f, Narrow (n i)
  drop : ∀ᶠ i in s.U.f, ∀ X Y : M.N i, ∀ f : Mor X Y,
    (len _).rk ((n i).eval.map f) ≤ (len _).rk ((p₀ i).eval.map f)
  shade : ∀ᶠ i in s.U.f, ∃ S : (p i).Shade (n i), S.Sound
  loose : q.Loose
  clear : ∀ᶠ i in s.U.f, ∀ X (E : (h i).c.Cut X), (h i).sal E
  dim : O.dim ≤ d
  mix : O.native.Mixable
  mono : Monotone fee
  live {x y} : XP.Live s.F a x y → O.Live (q.paint (s.here x)) (fee y)
  rated {x y A} : XP.Live s.F a x y → Chip s b x y A →
    ∀ᶠ i in s.U.f, ∀ v, punch i y (A i) v → g.Rated n i y (A i) v
  zero {x A} : XP.Live s.F a x 0 → Chip s b x 0 A →
    ∀ᶠ i in s.U.f, (g.panel h 0).cut i (A i) = ⊤
  clip {x A} : x ∈ X → s.F.White x → Claim s b x 1 A → Clip q fee a δ g x A
  price {x y A m} : XP.Live s.F a x y → OrdMark s x A m →
    (h.cash s m).pays (fun i => gap ((g.panel h y).cut i (A i)) ((deep h).cut i (A i))) (r x y)

/-- Arbitrarily fine sponsorship. -/
def Funding : Prop :=
  ∀ X : Finset Qty, ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧
    ∃ (n p : Lamps M) (h : Holders p) (σ : Type) (O : Pillar.Orchard σ)
      (q : Custodian.Period s h O) (fee : ℚ →+ O.Fee), Sponsor s p₀ b punch d a g r δ X n q fee

end

class PaycheckKit : Prop where
  pledge {I : Type} {s : Station I} {M : Machine I}
      {p : Lamps M} {b : ℕ} {punch : XP.Brand M} {d : ℕ} {a a' : ℚ}
      {g : Award M} {r : Qty → ℚ → ℝ} {D : Duplex p ℚ} :
    0 < a → a < a' →
    Target s b punch a g r D → Funding s p b punch d a' g r →
    XP.Pledge s b punch d a D

end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
