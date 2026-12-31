module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Votive
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.Price.PeakAPI
public import OAI.NumberTheory.Langlands.BandDef

/-!
# Numerical inlet for the peak zoom argument

A Podium is a two-variable venue: aperture and horizontal ruling.
The latter is already net of overhead; width b at aperture a costs
nominal horizontal price width b-K.C*a. We use receipt polynomials
for two charges, e.g. assembled from jump measurements. Though not
required holomorphic by any independent prescription, in applications
they are polynomials because of translated chi costs.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Lab _root_.CategoryTheory Filter Topology


/-- Venue and receipts. -/
structure Podium extends Venue (orthant Bool) where
  panel : Side → C.Obj → Bivar

namespace Podium

variable (V : Podium)

/-- Order coordinates as in `Bivar` (aperture first). Order prices
horizontal (base) then vertical (aperture). -/
def pos (z w : ℂ) (i : Bool) := if i then z else w

/-- Fare, including closed-tube points. -/
def fare (z w : ℂ) := V.P.fare (pos z w)

/-- Payment of the static request at aperture a and total width b,
price z, computed via the podium's own fare at a boundary point. -/
def due (K : Key) (a b : ℝ) (z : ℂ) :=
  V.fare (K.source a b z) (-a)

/-- Consistency, including an allowed discrepancy η between receipts. -/
structure Valid (K : Key) (η : ℝ) : Prop where
  ok : K.OK
  rat : ∃ r : ℚ, (r:ℝ) = K.C
  nonneg : 0 ≤ η
  bench : V.P.Bench K.D
  degree (s X) : (V.panel s X).totalDegree ≤ K.D
  balance (X) (a b : ℚ) : 0 < a → a ≤ 1 →
    ‖ev (V.panel .X X) a b - ev (V.panel .Y X) a b‖ ≤
      η * (V.due K a b Complex.I X).m

/-- Vertical drop datum. A witness coefficient bound is built into the
rate `K.bound` via the zoom theorem. -/
structure Sharp (K : Key) (A : ℝ) : Prop where
  drop (z : ℂ) : 0 < z.im →
    ∃ F, Price.Drop (fun w => V.P.price (pos z w)) F K.D K.d z.im A
  gamma : K.γ = Price.peak.γ K.D
  bound : K.bound = Price.peak.bound K.D A

/-- One payout: enhanced boundary evaluation with bill and prices. -/
structure Slot (V : Podium) where
  side : Side
  a : ℚ
  b : ℚ
  D : DGCat.{0}
  [stable : Stable D]
  eval : Enh V.C D
  price : ℂ → Price D.triCat
  bill : D.Obj → ℂ

attribute [instance] Slot.stable

variable {V}

/-- Slot respects panel and dues. -/
structure Slot.Sound (q : V.Slot) (K : Key) : Prop where
  pos : 0 < q.a
  complete (z : ℂ) : 0 < z.im → (q.price z).Complete
  close (z : ℂ) : 0 < z.im → ∃ c, (q.price Complex.I).Close (q.price z) c
  capped : ∃ c, (q.price Complex.I).Capped q.bill c
  receipt (X) : q.bill (q.eval.ob X) = ev (V.panel q.side X) q.a q.b
  fare (X) (z : ℂ) : 0 < z.im →
    (q.price z).fare (q.eval.ob X) = V.due K q.a q.b z X

variable (V)

/-- Every request has at least one representative slot with a uniform
bill cap. -/
def Open (K : Key) :=
  ∀ s : Side, ∃ k : ℝ, ∀ (a b : ℚ), 0 < a → ∃ q : V.Slot,
    q.side = s ∧ q.a = a ∧ q.b = b ∧ q.Sound K ∧
    (q.price Complex.I).Capped q.bill k

/-- Tiny lift into a podium on raw objects.
Allow an O(aperture) change of horizontal price argument. -/
def Tiny (K : Key) (vol : ℝ) {C : DGCat.{0}} (G : Enh C V.C) (f : Hear C) :=
  ∃ L : ℝ, ∀ z : ℂ, 0 < z.im → ∀ X : C.Obj,
    Tendsto
      (fun a : ℚ => (vol * (a:ℝ)^K.d)⁻¹ •
        V.fare (z + ↑(L * a)) (-a) (G.ob X))
      (𝓝[>] (0:ℚ)) (𝓝 (f z X))

/-- Payout assertion. -/
def Settled (K : Key) (vol η : ℝ) (X : Diag seq V.C) (inp : ℂ → Fare) :=
  ∃ s : Score, s.OK K inp η ∧
  ∀ q : V.Slot, q.Sound K → ∃ Y, ∃ u : q.eval.comp X ⟶ Y,
    (q.price Complex.I).SRC u ∧
    Answer K inp s q.side q.a q.b (vol * (q.a:ℝ)^K.d)
      (fun z => (q.price z).fare (Y.ob 0)) (q.bill (Y.ob 0))

end Podium

/-- Interface for the zoom argument. -/
class PodiumLaw : Prop where
  settled {V : Podium} {K η A vol}
    {C : DGCat.{0}} [Stable C] {G : Enh C V.C} {f : Hear C} {X inp} :
    V.Valid K η → V.Sharp K A → V.Open K → 0 < vol → V.Tiny K vol G f →
    Realizes f X inp → V.Settled K vol η (G.comp X) inp

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
