module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensLaw
public import OAI.NumberTheory.Langlands.ERealDefs

/-!
# Engine for passive sensor return

Data, without laws yet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {I : Type}

/-- Activation engine for a given palette. Fees are absolute (not per unit
mass) and independent of choice of ranking (unlike `F.fee`). -/
structure Engine (F : Surface K S) (P : Palette S K.G I) where
  /-- Negative twisted fee. -/
  degree (X : Shape K) : Degree ((F.slot X).Cut P.full)
  /-- Response. Input: ν-ranked drive in `A`. Target `X` in either ranking.
  Only specified off the activation support. -/
  react {A : Shape K} (D : (F.slot A).Cut P.core) (X : Shape K) : (F.slot X).Flag P.core
  /-- Half second moment. -/
  pot {A : Shape K} (D : (F.slot A).Cut P.core) : ℝ

variable {F : Surface K S}

/-- μ-length of a cut. -/
def lenμ {X : Shape K} {B} (W : (F.slot X).Cut B) : ℝ :=
  (F.occ W).mass

/-- ν-length of a cut. -/
def lenν {X : Shape K} {B} (W : (F.slot X).Cut B) : ℝ :=
  (F.occ W).moment

/-- Cylinder of cut to full stock. -/
def Palette.expand (P : Palette S K.G I)
    {X : Shape K} (D : (F.slot X).Cut P.core) : (F.slot X).Cut P.full :=
  (F.slot X).push P.corePort D

namespace Engine

variable {P : Palette S K.G I} (E : Engine F P) {X : Shape K}

def fee (W : (F.slot X).Cut P.full) : EReal :=
  -E.degree X W

/-- Integrated fee over levels. -/
def cost (a b : ℝ) (T : (F.slot X).Flag P.full) : EReal :=
  eIntegral (volume.restrict (Set.Ioc a b)) (fun t => E.fee (T.ge t))

/-- Intercept of twisted fee. -/
def xi (W : (F.slot X).Cut P.full) : EReal :=
  E.fee W - ↑(X.thick.mass * lenν W : ℝ)

variable {A : Shape K}

/-- Deficit budget of ignition (we use a coarse upper bound). -/
def budget (D : (F.slot A).Cut P.core) : EReal :=
  E.fee (P.expand D) + ↑(A.mass * A.thick.mass : ℝ)

/-- Cylinder extension of response. -/
def full (D : (F.slot A).Cut P.core) (X : Shape K) : (F.slot X).Flag P.full :=
  (F.slot X).run P.corePort (E.react D X)

/-- L¹ mismatch of response at a lens. -/
def gap (D : (F.slot A).Cut P.core) (d : Shot) (X Y : Shape K) : ℝ :=
  ((F.left d X Y).flag (E.react D X)).d1 ((F.right d X Y).flag (E.react D Y))

/-- Budget for integrated mismatch and response fee. `A`, `X` ν-ranked. -/
def allowance (D : (F.slot A).Cut P.core) (X : Shape K) : EReal :=
  ↑(A.mass * X.energy : ℝ) +
  ↑(A.mass + X.mass : ℝ) * E.budget D +
  ↑(A.mass * (A.mass + X.mass) * X.thick.mass : ℝ)

end Engine

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
