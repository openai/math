module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.VertexWinding
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ScalarBounds

/-!
# ActualCosts: actual prices in both scores

*Arithmetic estimates*, H.6, K.3.

* `WindingLayout.Locus`: markings and the frames in which to read.
* `now`: prescribed state (young glow).
* `Upbeat`: realization at high listeners, in a joint carton
  without the modes; defined by the criterion `Lives`, with
  canonical example `today`.
* `ActualCosts`: every auxiliary hit is cheap; actual H6 costs
  at any clear pair are small. Both in the young system and
  at the high listeners.

Sources and
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Equiv Filter _root_.Topology
open scoped Alphabet UpperHalfPlane

namespace Upbeat

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput}

abbrev floor (F : ThermalInput) (X Y : Type) [Alphabet X] [Alphabet Y] (n : ℕ) :=
  F.page n X ◇ F.page n Y

variable {X Y : Type} [Alphabet X] [Alphabet Y]

abbrev dance (F : ThermalInput) (n : ℕ) (π : Perm (X × Y)) :
    (F.page n X ◇ F.page n Y) ⇝ (F.page n X ◇ F.page n Y) :=
  AdmissibleGate.perm (AnnularComparison.pageBoth (pageLen F.B n) π)

variable [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (r : F.SynchronizedShift F.A)

/-- A realization of the joint data, in separate-page layout. -/
def Lives (x : r.G (X × Y)) (p : ∀ c : r.Listener, AuxiliaryCompletion F.C F.Bin (floor F X Y c.n)) : Prop :=
  r.season.Rings x fun c => run (F.zipG c.n X Y) (p c)

def Cheap (π : Perm (X × Y)) (x : r.G (X × Y)) (e : ℝ) : Prop :=
  dist (run π x) x < e * √(Real.log F.k) ∧
    ∀ p, Lives r x p → ∀ᶠ c in r.season.L,
      dist (run (dance F c.n π) (p c)) (p c) < e * uMac F.k c.n

variable {U : TopologicalSpace.Opens ℂ} {f : ℍ → U} (R : Roof f)
    (a b : R.T) (l : ℝ)

/-- Cheap H6 fee at the specified twinned holes. -/
def Paid (π τ : deck R.b → Perm (X × Y)) (x y : r.G (X × Y)) (e : ℝ) : Prop :=
  F.k^2/2 * R.tab a b l (fun γ => run (π γ) x) (fun γ => run (τ γ) y)
    < e*F.k*Real.log F.k ∧
    ∀ p q, Lives r x p → Lives r y q → ∀ᶠ c in r.season.L,
      R.tab a b l (fun γ => run (dance F c.n (π γ)) (p c)) (fun γ => run (dance F c.n (τ γ)) (q c))
      < 2^c.n * (e*F.k*Real.log F.k)

end Upbeat

open Upbeat

namespace WindingLayout

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    (L : WindingLayout b a)

/-- Point of prescription and frames (β carries to chosen mark). -/
structure Locus where
  y : b.Y
  β (j : b.B) : L.Gauge j

namespace Locus

variable {L}

def main {A : Arena} (G : Glow A) (T : Therm) (J : ℝ)
    (f : MarkingTests V A) (z : L.Locus) :=
  L.rack.perform G T J (L.relabelBy z.β 1) (L.blockTunes f z.y)

/-- Prescribed state excluding modes. -/
def now {A : Arena} (G : Glow A) (T : Therm) (J : ℝ)
    (f : MarkingTests V A) (z : L.Locus) :=
  z.main G T J f ⊠ L.rack.bill G T J

/-- Canonical realization. -/
def today [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (r : F.SynchronizedShift F.A) (T : Therm) (J : ℝ)
    (f : MarkingTests V F.A) (z : L.Locus)
    (c : r.Listener) : AuxiliaryCompletion F.C F.Bin (floor F L.X L.Y c.n) :=
  (c.act (z.main r.G T J f)).val ⊠ AuxiliaryCompletion.put F.Bin (L.outlay F T J c.n)

theorem today_lives [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (r : F.SynchronizedShift F.A) (T : Therm) {J : ℝ} (h : 0 ≤ J)
    (f : MarkingTests V F.A) (z : L.Locus) :
    Lives r (z.now r.G T J f) (z.today r T J f) :=
  r.jointEstimate.prod (r.season.rings_act _) (r.jointEstimate.step _ h (add_nonneg h T.width_nonneg))

open Matrix

/-- At the auxiliary section with the selected column. -/
structure Rings (t : Tent V) (z : L.Locus) (j : b.B) (i : b.rank j)
    (v : b.rank j → DigitRing L.K.len) : Prop where
  base : (b.f j).P.base (z.y j) ∈ t.m.S
  lands : z.y j ∈ (b.f j).P.landing
  column : (z.β j).val *ᵥ v = fun k =>
    ((b.f j).brass.gen.note ((t.g.L.chord (b.key j)).name i) (z.y j) k : DigitRing L.K.len)

/-- On an edge with lifts p and q. -/
structure Pair (D k : ℝ) (z w : L.Locus) (j : b.B) {u} (s : HyperbolicMarking (b.f j).P u)
    (p q : ℍ) : Prop where
  left : s.loft.mark p = z.y j
  right : s.loft.mark q = w.y j
  same (i : b.B) (hi : i ≠ j) : z.y i = w.y i
  clear : Edges ((b.f j).P.U u) (s.p p) (s.p q) D k

/-- Hole labels: push to marks then deck action. -/
def overlay {α : Type} (τ : α → Perm L.X) (z : L.Locus) (i : α) : Perm (L.X × L.Y) :=
  L.joint (τ i * L.relabelBy z.β 1)

end Locus

def Compatible (j : b.B) {u} (s : HyperbolicMarking (b.f j).P u) (R : Roof s.p)
    (τ : deck R.b → Perm L.X) : Prop :=
  ∀ γ, τ (R.ψ γ) = L.rack.permAt j (s.label (b.f j).brass L.K γ)

structure Light [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (r : F.SynchronizedShift F.A) (T : Therm) (J : ℝ) (f : MarkingTests V F.A)
    (t : Tent V) (D d h ε : ℝ) : Prop where
  hit {z : L.Locus} {j i v} (rings : z.Rings t j i v) (rev : Bool) :
    Cheap r (L.rack.hit false j rev i v) (z.now r.G T J f) h
  hole {z w : L.Locus} {j : b.B} {u} {s : HyperbolicMarking (b.f j).P u} {p q : ℍ}
      (pair : z.Pair D F.k w j s p q)
      (R : Roof s.p) (τ : deck R.b → Perm L.X) (agr : L.Compatible j s R τ) :
    Twins ((b.f j).P.U u) (R.b (R.q p)) (R.b (R.q q)) (-d*F.k) ∧
    Paid r R (R.q p) (R.q q) (-d*F.k) (z.overlay τ) (w.overlay τ)
      (z.now r.G T J f) (w.now r.G T J f) ε

end WindingLayout

open LimitStates

def ActualCosts : Prop :=
  ∀ [Digit] [Arena.Facts] [OriginalSpaceLaws] {α : Type} (Z : ThermalSequence α)
    {N : ℕ} {T : Therm} {W : Square Z.B T} (_ : GridBounds Z.K N W)
    {V : Chapel} {E : ∀ j, ArchChart (V.f j).brass} (_ : ∀ j, (E j).Plays N)
    (b : TestBlocks V) (t : Tent V) (D R : ℝ),
    ∃ ε : α → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε Z.U (𝓝 0) ∧
      ∀ᶠ d in atTop, ∀ h > 0, ∀ᶠ i in Z.U,
        ∀ {I : Type} {a : Hour V I} (L : WindingLayout b a) (J : ℝ), 0 ≤ J → J ≤ R →
        ∀ r : (Z.fuel i).SynchronizedShift (Z.fuel i).A,
          L.Light r T J (fun j => (E j).deposit W i) t D d h (ε i)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
