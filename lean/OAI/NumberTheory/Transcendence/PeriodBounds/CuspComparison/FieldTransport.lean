module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MovingFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotApproximation


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates GateCosts SurfaceMetric LocalCusp SurfaceEnergy Filter
open scoped Alphabet NNReal ENNReal UpperHalfPlane MatrixGroups

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  [F.Admit Bool] (l : Level) [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] (n : ℕ)

variable {R : LevelThreeModel}

/-- Total budget from per-sheet budget. -/
def gross (r : Roof R.p) (j : ℝ) : ℝ := Nat.card (deck r.b) * j

abbrev view (r : Roof R.p) (τ : ℍ) : r.cap.X := r.cap.ι (r.q τ)

/-- Weld data with core condition, in starting chart b. -/
structure Start (r : Roof R.p) (b : Frame) (H J : ℝ) where
  ψ : ℝ≥0 → r.cap.X → Dome F.C F.Bin (F.page n l.GridCoordinate)
  steady : Steady ψ
  core (D) (τ : ℍ) (hτ : inCore H τ) (w) (g : l.F → ComplexGL l.Wire)
      (hg : ∀ f, (g f).val = l.gate b w τ f) :
    ψ D (view r τ) = travel g (bar l F n 0 D)
  budget (D) (hd : 0 < D) : cost (ψ D) ≤ ENNReal.ofReal (F.unit n ^ 2 * gross r J)

variable (R) in
def tiller : deck R.p →* (box F l ≃ᵢ box F l) :=
  (transport F l).comp <| (LPerm _).comp <|
    ((CongruenceSubgroup.Gamma 3).subtype).comp R.gamma.symm.toMonoidHom

abbrev direction (D : ℝ≥0) :=
  F.bottomRay n l.F l.A Bool D.coe_nonneg 0 (Equiv.refl _)

def duration (D : ℝ≥0) : ℝ≥0 := (1 + (D : ℝ)).toNNReal

def inFrame (b b' : Frame) (γ : SL(2,ℤ)) (D : ℝ≥0) :=
  (direction F l n D).map (isometry_run (F.mapG n (l.faceChange b b' γ) ⨷ idG))

structure ChartControl : Prop where
  turn (b b' : Frame) (γ) (D) (hb : refract γ b = b') :
    ∃ a : l.Carry b b' γ,
      inFrame F l n b b' γ D =
        F.bottomRay n l.F l.A Bool D.coe_nonneg
          (fun x => -red l.N (a.t (a.e.symm x))) (LPerm _ γ)

section

variable {F l n} {r : Roof R.p} {b : Frame} {H J : ℝ} (s : Start F l n r b H J)

def Start.Square : Prop := cost (s.ψ 0) ≤ ENNReal.ofReal (F.unit n ^ 2 * gross r J)

def board (D : ℝ≥0) := fun z => s.ψ D z ⊠ F.blank n l.A D

/-- Field in sheet layout after moving. -/
def sail (D : ℝ≥0) : r.cap.X → sheet F l n :=
  focus F l n b ∘ (direction F l n D).flow (duration D) ∘ board s D

/-- Whole finite path with sheet interpretation in core charts. -/
structure CoverFieldLaws : Prop where
  setup (D) :
    cost (board s D) = cost (s.ψ D) ∧
    Slide (board s D) (direction F l n D) (duration D) ∧
    cost (sail s D) ≤ cost (board s D)
  contraction (D) (z w) :
    dist (sail s D z) (sail s D w) ≤ dist (s.ψ D z) (s.ψ D w)
  steady : Steady (sail s)
  sheets (γ : SL(2,ℤ)) (τ₀ : ℍ) (hc : inCore H τ₀) (τ : ℍ)
      (ht : γ • τ₀ = τ) (b' : Frame) (hb : refract γ b = b')
      (D) (w) (g : l.F → ComplexGL l.Wire) (hg : ∀ f, (g f).val = l.gate b' w τ f) :
    let z := view r τ₀
    let x := travel g (bar l F n 0 D)
    run (F.mapG n (l.faceChange b b' γ)) (s.ψ D z) = x ∧
    turn F l n (LPerm _ γ) (sail s D z) =
      focus F l n b' ((inFrame F l n b b' γ D).flow (duration D) (x ⊠ F.blank n l.A D))

end

section

variable {l} {τ : ℍ} {β : Plane ℝ} {k Z : ℝ} {a : Frame}

def pages (D : ℝ≥0) (v : Voyage τ β k Z (l.starts a τ)) : Circle → sheet F l n :=
  fun ζ => litPage F l n D (l.read a (v.knot ζ))

def shelf (v : Voyage τ β k Z (l.starts a τ)) :=
  shelve F l (receipt F.A v)

structure Interchange (v : Voyage τ β k Z (l.starts a τ)) : Prop where
  page (D) : Simple (pages F n D v)
  labels : Simple (shelve F l ∘ slips F.A v)
  center : shelf F v = ThetaGates.center (shelve F l ∘ slips F.A v)
  painted : F.Paint n (fun j => ThetaGates.center (pages F n (depth F j) v)) (shelf F v)

/-- Adequacy of a chart-local knot approximation. -/
def Seat (v : Voyage τ β k Z (l.starts a τ)) (C : ℝ) (D : ℝ≥0) : Prop :=
  ∃ (w : l.Half) (g : l.F → ComplexGL l.Wire),
    (∀ f, (g f).val = l.gate a w τ f) ∧
    dist (ThetaGates.center (loops F n D v)) (travel g (bar l F n 0 D)) ≤ F.unit n * C

def UniformFieldCost (v : Voyage τ β k Z (l.starts a τ)) (C : ℝ) : Prop :=
  ∀ D, Seat F n v C D

end

section

variable {F l n} {r : Roof R.p} {b : Frame} {H J : ℝ}

/-- The limit field on compactification. -/
structure Dock (s : Start F l n r b H J) where
  field : r.cap.X → box F l
  hold : Hold field
  bounded : ∃ C, ∀ D z, dist (sail s D z) (basePage F l n D) ≤ C
  painted (z) : F.Paint n (fun j => sail s (depth F j) z) (field z)
  budget : cost field ≤ ENNReal.ofReal (gross r J)

variable (hc : Coast R.g R.p) (s : Start F l n r b H J)

/-- Through limit, regularization and descent on the same roof,
including the monodromy factorization. -/
structure Landing where
  dock : Dock s
  f : r.cap.X → box F l
  regular : Lip f
  nearby (z) : dist (dock.field z) (f z) ≤ 1
  budget : cost f ≤ cost dock.field + ENNReal.ofReal (gross r (1/F.k))
  pylon : TransportedCoverField hc r (tiller F l R)
  loaf : CompactifiedDeckAction r (tiller F l R)

variable {hc s} (p : Landing hc s)

def ψUp := p.loaf.symmetrize p.f
def psi : ℍ → box F l := ψUp p ∘ view r

/-- Cost after descent. -/
structure DescendedField : Prop where
  regular : Lip (ψUp p)
  tame : (Expo.shore R.g hc).Tame (tiller F l R) (psi p)
  budget : (Expo.shore R.g hc).cash (psi p) ≤ J + 1/F.k

/-- Simultaneous chart estimates before limit, in limit, after descent. -/
structure CoreTransportError : Prop where
  error (γ : SL(2,ℤ)) (τ₀ : ℍ) (hτ : inCore H τ₀)
      (τ : ℍ) (ht : γ • τ₀ = τ) (a : Frame) (ha : refract γ b = a)
      {β k Z} (v : Voyage τ β k Z (l.starts a τ))
      (C) :
    let z := view r τ₀
    let e : Equiv.Perm l.S := LPerm _ γ
    let y := shelf F v
    (∀ D, Seat F n v C D →
       dist (turn F l n e (sail s D z)) (ThetaGates.center (pages F n D v)) ≤ F.unit n * C) ∧
    ((∀ D, 0 < D → Seat F n v C D) →
      dist (transport F l e (p.dock.field z)) y ≤ C ∧
      dist (transport F l e (psi p τ₀)) y ≤ C + 1)

end

structure FieldTransportData : Prop where
  switch : IsometricDigitMaps F l
  lamp : FocusLaws F l n
  turn : ChartControl F l n
  interchange {τ β k Z} {a} (v : Voyage τ β k Z (l.starts a τ)) : Interchange F n v
  sail {R : LevelThreeModel} {r : Roof R.p} {b H J} (s : Start F l n r b H J) : CoverFieldLaws s
  land {R : LevelThreeModel} (hc : Coast R.g R.p) {r : Roof R.p} {b H J} (s : Start F l n r b H J)
    (coast : ∃ τ, inCore H τ) (kills : ∃ w : l.Half, CuspControl r b w) (hJ : 0 ≤ J) :
    ∃ p : Landing hc s, DescendedField p
  all {R : LevelThreeModel} {hc : Coast R.g R.p} {r : Roof R.p} {b H J}
    {s : Start F l n r b H J} (p : Landing hc s) (hJ : 0 ≤ J) : DescendedField p
  shrink {R : LevelThreeModel} {hc : Coast R.g R.p} {r : Roof R.p} {b H J}
    {s : Start F l n r b H J} (p : Landing hc s) :
    ∃ q : Landing hc s, q.dock = p.dock ∧
      (∀ z, dist (q.dock.field z) (q.f z) < 1) ∧
      cost q.f ≤ cost q.dock.field + ENNReal.ofReal (1/F.k)
  leeway {R : LevelThreeModel} {hc : Coast R.g R.p} {r : Roof R.p} {b H J}
    {s : Start F l n r b H J} (p : Landing hc s) : CoreTransportError p

/-- Level of the chosen radix. -/
def Powered (l : Level) : Prop :=
  (Digit.val = 2 ∨ Digit.val = 5) ∧
  ∃ i j : ℕ, l.N = Digit.val ^ i ∧ l.M = Digit.val ^ j

/-- FieldTransportData supplied at this price and height, for every quenched roof.
Degree, budget and existence refer to the same run throughout. -/
def Delivered (H J : ℝ) : Prop :=
  FieldTransportData F l n ∧ ∀ (R : LevelThreeModel) (hc : Coast R.g R.p) (b : Frame) (w : l.Half),
    (∃ r : Roof R.p, CuspControl r b w ∧ R.Deep r l.den) ∧
    ∀ r : Roof R.p, CuspControl r b w →
      ∃ (s : Start F l n r b H J) (p : Landing hc s), s.Square ∧ DescendedField p

class CuspTransport : Prop where
  reef : Nonempty LevelThreeModel
  coast (R : LevelThreeModel) : Coast R.g R.p
  alphabets [Digit] (l : Level) (h : Powered l) :
    Alphabet l.S ∧ Alphabet l.F ∧ Alphabet l.A ∧ Alphabet (l.F × l.A)
  bit [Digit] (F : ThermalInput) [F.Policy] : F.Admit Bool
  sailings [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
    [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.Admit Bool] [F.MatchedTemperature]
    (l : Level) [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] (n : ℕ) :
    FieldTransportData F l n
  supply : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
      [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.Admit Bool] [F.MatchedTemperature]
      (l : Level) [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] (n : ℕ),
    Powered l → Delivered F l n H (C / F.k + C' / F.k ^ 2)
  rates (K : Set ℍ) (hK : IsCompact K) (B : Set (Plane ℝ)) (hB : IsCompact B)
    (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ Set.range inc) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ k in atTop, ∀ l : Level, ∀ᶠ Z in atTop,
      ∀ τ ∈ K, ∀ β ∈ B, ∀ a,
      ∀ v : Voyage τ β k Z (l.starts a τ),
      ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
        [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] (n : ℕ),
      F.k = k → UniformFieldCost F n v C

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp
