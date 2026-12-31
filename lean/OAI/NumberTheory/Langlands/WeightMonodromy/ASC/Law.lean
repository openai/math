module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Drive

/-!
# Engine laws for passive sensor return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {I : Type}

/-- Off-support response target. -/
structure Off (A X : Shape K) : Prop where
  regular : X.Regular
  short : X.Short
  apart : A.Apart X

/-- Covariance of score with indicator. Intended for lattices of
total rank one or zero. -/
def covCut {L : Type*} [CompleteLattice L] [Ranked L] (T : Score2 L) (W : L) : ℝ :=
  T.pair (.ind W) - T.mean * rk W

namespace Engine

variable {F : Surface K S} {P : Palette S K.G I} (E : Engine F P)

structure FeeLaw : Prop where
  nonneg {X : Shape K} (reg : X.Regular) (short : X.Short) (W : (F.slot X).Cut P.full) :
    0 ≤ E.fee W
  total {X : Shape K} (reg : X.Regular) (short : X.Short) :
    E.fee (X := X) ⊤ = ↑X.energy
  dry {X : Shape K} (reg : X.Regular) (short : X.Short)
      (d : S.Cut P.dry) (W : (F.slot X).Cut P.full)
      (h : (F.slot X).st (S.push P.dryPort d) ≤ W) :
    E.fee ((F.slot X).st (S.push P.dryPort d)) ≤ E.fee W
  /-- Second keep is on a clear register (for this twisted fee). -/
  clear {X : Shape K} (reg : X.Regular) (short : X.Short) (t : ℝ) :
    E.fee (P.expand ((F.slot X).st (P.k'.ge t))) ≤ ↑X.energy
  xi_into {Y X : Shape K} (h : Y.Starts X)
      (ry : Y.Regular) (rx : X.Regular) (short : X.Short)
      (W : (F.slot Y).Cut P.full) :
    E.xi (F.into h W) = E.xi W
  charges {ι : Type} [Fintype ι] {X : Shape K} (reg : X.Regular) (short : X.Short)
      (d : ι → Shot) (Y : ι → Shape K) (h : Shot.Star d X Y)
      (U W : (F.slot X).Cut P.full) :
    E.fee (U ⊔ W) + E.fee (U ⊓ W) +
        ↑(∑ i, (d i).area X (Y i) * (F.left (d i) X (Y i)).gain U W : ℝ)
      ≤ E.fee U + E.fee W

/-- Flame laws for a drive D and an off-support slot X. -/
structure Flame {A : Shape K} (D : (F.slot A).Cut P.core) (X : Shape K) : Prop where
  range : (E.react D X).InRange 0 A.mass
  mean (pos : 0 < X.mass) : (E.react D X).mean = A.mass * rk D
  crop {Y : Shape K} (h : Y.Starts X) (off : Off A Y) :
    (F.crop h).flag (E.react D X) = E.react D Y
  /-- Latch preservation at a known scale `κ`. -/
  latch (hi : X.side = .high) (pos : 0 < A.mass)
      (κ : ℝ) (hκ : 0 < κ)
      (latched : Layers (fun d => P.Latched S.screen (d.scale κ) 1) D) :
    P.Latched (F.slot X) ((E.react D X).scale (κ / A.mass)) 1
  /-- Pressure: intersections across shots. -/
  send (low : X.side = .low) (W : (F.slot X).Cut P.full)
      {ι : Type} [Fintype ι] (d : ι → Shot) (h : Shot.Star d A (fun _ => X)) :
    ↑(∑ i, F.hit (d i) (P.expand D) W : ℝ) ≤
      E.fee W + ↑(A.thick.mass * lenν W : ℝ) + E.budget D +
      ↑(X.mass * (E.full D X).pair (.ind W) : ℝ)
  /-- Pressure: mismatch across shots. -/
  mismatch (hi : X.side = .high) {ι : Type} [Fintype ι]
      (d : ι → Shot) (Y : ι → Shape K) (h : Shot.Star d X Y)
      (high : ∀ i, (Y i).side = .high) (off : ∀ i, Off A (Y i)) :
    ↑((∑ i, (d i).area X (Y i) * E.gap D (d i) X (Y i)) / 2 : ℝ) ≤
      E.allowance D X
  /-- Pressure: response cost. -/
  bill (hi : X.side = .high) :
    E.cost 0 A.mass (E.full D X) ≤ E.allowance D X

/-- Engine laws: fees, pressure and potential. -/
structure Law : Prop extends E.FeeLaw where
  flame {A X : Shape K} {D : (F.slot A).Cut P.core}
      (drive : Drive D) (off : Off A X) : E.Flame D X
  pot_zero {A : Shape K} {D : (F.slot A).Cut P.core}
      (drive : Drive D) (zero : A.mass = 0) : E.pot D = 0
  pot_lower {A : Shape K} {D : (F.slot A).Cut P.core}
      (drive : Drive D) (c r a b : ℝ) (hc : 0 < c) (ha : a ≤ 0) (hb : 0 ≤ b) :
    let z := (P.cold.scale c).addConst r
    (∫ t in Set.Ioc a b, A.mass * rk (D ⊓ (F.slot A).st (z.ge t)) - t * rk (z.ge t))
      + a * (A.mass * rk D) - a^2 / 2 ≤ E.pot D
  pot_step {A X A' : Shape K} {D : (F.slot A).Cut P.core}
      {W : (F.slot X).Cut P.core} {D' : (F.slot A').Cut P.core}
      (drive : Drive D) (driveW : Drive W) (drive' : Drive D') (ext : Extend D W D') :
    E.pot D' - E.pot D ≤ X.mass * (E.react D X).pair (.ind W) + X.mass^2

end Engine

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
