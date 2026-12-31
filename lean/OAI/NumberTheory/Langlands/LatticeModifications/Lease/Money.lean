module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Agreement
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds

/-!
# Agreement pays unary backing throughout solo return legs

Upgrade rooms, steps and hops. `PairTreaty` is downstream.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open ArithmeticIntersections Arith ArithmeticShtukas Choreo Supply Emission Filter
open Cuisine Primetime Stereo Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}]

section
omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit]

lemma unary_ne {p : Nat.Primes} {l : S.Scope p} {a} (θ : Tune l a) (i) :
    (subface θ.pair i).Nonempty := by
  cases i
  · exact ⟨_,θ.left.2⟩
  · exact ⟨_,θ.right.2⟩

lemma unary_sub (t : Twin) (i) :
    subface t i ⊆ t.face := by
  cases i
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

lemma joint_ne {p : Nat.Primes} {l : S.Scope p} {a} (θ : Tune l a) :
    θ.pair.face.Nonempty :=
  (unary_ne θ false).mono (unary_sub _ _)

end

omit [VelocityKit] in
private lemma unaryDeck {P : Pulp W} {I : Type} {U : UFrame I} {d : Deck U}
    {a} {θ : Tune P.l a} (h : P.OnDeck θ.pair.face d) (i) :
    P.OnDeck (subface θ.pair i) d :=
  ⟨unary_ne _ _, h.under, fun _ m => (unary_sub _ _).trans (h.covers _ m)⟩

namespace Agreement

variable [Reamp.{0}] [Serre.Available.{0}]

variable (P : Stay W) {a : S.QuakeShape}
variable (t : Terrain P.l (fun _ => a)) (θ : Tune P.l a) (j : ℚ)
variable (pol : P.act.Polished)

variable {P t θ j pol}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {o : Bool → P.seat.Opals} {z : Zoom θ.pair Z}


variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : J → ℝ}

local notation "A" => P.pulp t
local notation "root" => P.seat.dials I
local notation "cap" => Lander.Plate.buttons (P.plate pol) w
local notation "deg" => (fun (_ : ℕ) => S.clock.totalDim)
local notation "seat" => (fun i => P.seat.lights (o i) I)
local notation "torch" => (fun i => Pulp.glimmer A pol (o i) w)
local notation "high" => θ.high j

variable (h : Agreement P t θ j pol o z) (duty : (P.pulp t).Duty pol)
include h duty

lemma seatRoom {d : Deck U} {m} {r : Recipe U ((P.seat.years I).lamp m) Z}
    (rank : (A).RankDeck θ.pair.face d m) (room : Room high root deg r) [Gusts W] :
    PairRoom z root deg r seat where
  toRoom := h.hi.symm ▸ room
  pos := h.apertures
  backed i := by
    have deck : (A).RankDeck (subface θ.pair i) d m :=
      ⟨unaryDeck (P := A) (θ := θ) rank.toOnDeck i,rank.ok⟩
    obtain ⟨rate,s⟩ := h.stairs i
    have light := (duty.gust.loft s).brilliance deck
    exact ⟨d,P.seat.funds (o i) (deck.age duty.toAwake) light.lit⟩

lemma actRoom {d : Deck V} {m} {r : Recipe V (((P.film pol).years w).lamp m) Z}
    (act : (A).ActDeck θ.pair.face d m w) (room : Room high cap deg r) :
    PairRoom z cap deg r torch where
  toRoom := h.hi.symm ▸ room
  pos := h.apertures
  backed i := by
    have deck : (A).ActDeck (subface θ.pair i) d m w :=
      ⟨unaryDeck (P := A) (θ := θ) act.toOnDeck i,act.ok,act.wide⟩
    obtain ⟨rate,s⟩ := h.stairs i
    have light := s.brilliance deck
    exact ⟨d,P.funds pol ((A).gift (o i)) (deck.age duty.toFits duty.warm) light.lit⟩

omit [GeneralizedBooleanAlgebra Z]

lemma step [Dust.ChartKit] {m n}
    {r : Recipe V (((P.film pol).years w).lamp m) Z}
    {v : Recipe V (((P.film pol).years w).lamp n) Z}
    (s : Stair high cap deg r v)
    (unary : ∀ i, ((P.film pol).years w).Incl V cap deg (subface θ.pair i) m n 1) :
    PairStair z cap deg r v torch where
  toStair := h.hi.symm ▸ s
  aligns i := P.aligns pol ((A).gift (o i)) duty.warm.ready (unary i)

lemma hop [W.Installed] [W.Equipped] [RankQuotients.{0}] {m n}
    {r : Recipe U ((P.seat.years I).lamp m) Z}
    {v : Recipe V (((P.film pol).years w).lamp n) Z} {c}
    {b : U.Branch V} (far : b.Far w) (pos : 0 < c)
    (g : Hop high ((A).shift pol b w) c root cap deg r v) :
    PairHop z ((A).shift pol b w) c root cap deg r v seat torch where
  toHop := h.hi.symm ▸ g
  pos := pos
  tw i := (duty.radiate far _ (o i) _ _).1

end Agreement
end OAI.NumberTheory.Langlands.LatticeModifications.Lease
