module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Heading

/-!
# Horizontal positive ingredient

Raw pledge API. Expected uses:

* Regard the appointment as a whole family of plates at horizontal fees.
  Coupons always within ambient arithmetic rank; at a finite width they
  include the deep part (which is also charged as their low part).
* Ordinary prices include limiting fee quotes.
* One year can authorize a step (on a word) by an admissible spigot.
  Use these as sparks to vote for an axis tuple.
* Steps must be ordinary; with positive fee increment, they must moreover
  be high marked. Step arity `d+1` is fixed, matched to the dimension.
* For Slow rails, permit twisting from any fixed subdivision.
  Syntax at the source, so spark transport through a lens is enough.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open PIT Supply

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Yearly authorizations, addressed also by step fee. -/
abbrev Brand (M : Machine I) :=
  ∀ i : I, ℚ → ButtonPass (M.R i)

/-- A high-marked plain step. -/
def Struck (F : Face) (K : Kit) (b : ℕ) (A : Tokens) :=
  ∃ m : Marker, K.Marked A m ∧ m.For F ∧ m.addr.batch = b ∧ (A \ m.word).Steps

/-- Auxiliary station to squeeze by high-marked steps. Usually b=3
(with station batch gate 5); for point-aperture steps b=0. -/
@[instance_reducible]
def struck (s : Station I) (b : ℕ) : Station I :=
  { s with starts := fun i => Struck s.F (s.K i) b }

variable (s : Station I) (b : ℕ) (punch : Brand M)

/-- A spark of width w and fee c. -/
def spark (w : Qty) (c : ℚ) (i : I) : ButtonPass (M.R i) :=
  fun A v => A ⊆ (s.K i).tokens ∧ A.Fits s.F ∧
    A.Plain ∧ A.width = w ∧ (0 < c → Struck s.F (s.K i) b A) ∧
    (M.bench i).rank v.carrier = 1 ∧ punch i c A v

/-- Plenty of sparks (before width/gate checks). -/
def Mints :=
  ∀ᶠ i in s.U.f, ∀ (c : ℚ) (A : Tokens), A ⊆ (s.K i).tokens →
    A.Fits s.F → A.Plain →
    ∃ v, punch i c A v ∧ (M.bench i).rank v.carrier = 1

variable (d : ℕ)

/-- Tuple pitched from fixed positive subdivision length k. -/
structure Pitched (k : ℕ) (w : Qty) (c : ℚ) {Y : Fin (d+1) → I → Tokens}
    {E : Battery M} (f : ∀ j, StepOp (Y j) E) : Prop where
  armed : ∀ᶠ i in s.U.f, Pressed (fun _ => spark s b punch w c i)
    (fun _ => k) (Forge.mixer f i)
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j h => Disjoint (Y j i) (Y h i))
  spare : RoleSpare s.U (full Y)

/-- Fee pledge on ordinary movement. -/
def Pitch (a : ℚ) (D : Duplex p ℚ) :=
  ∀ k w c, 0 < k → Live s.F a w c →
    ∀ {Y : Fin (d+1) → I → Tokens} {E : Battery M} (f : ∀ j, StepOp (Y j) E),
      Pitched s b punch d k w c f →
      WalksFee s D (head s.F a) (k • w) (k • c) f

/-- Zero high depth and common floor. -/
structure Flat (a : ℚ) (D : Duplex p ℚ) : Prop where
  zone : D.zone = Live s.F a
  low (c : ℚ) : D.lo c = (⊤ : Plate p).push p.τ
  zero : D.hi 0 = ⊤

/-- Continuous ordinary quotes along the whole ray, including endpoints. -/
def Quotes (a : ℚ) (D : Duplex p ℚ) :=
  ∀ x, ∃ r : ℚ → ℝ, Continuous r ∧ ∀ c, Live s.F a x c → D.Quote s x c (r c)

/-- Horizontal positive pledge. Issued with actual quote formulas in
the horizontal geometry application. Squeezing not included here; the
peeling argument is intended to derive it for high-marked starts. -/
structure Pledge (a : ℚ) (D : Duplex p ℚ) : Prop where
  flat : Flat s a D
  rates : D.Rates s (head s.F a)
  sales : D.Sales s (head s.F a)
  quotes : Quotes s a D
  mints : Mints s punch
  pitch : Pitch s b punch d a D

end OAI.NumberTheory.Langlands.LatticeModifications.XP
