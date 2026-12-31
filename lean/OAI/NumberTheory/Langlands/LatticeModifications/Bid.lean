module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feather
public import OAI.NumberTheory.Langlands.LatticeModifications.Eagle.Valid.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
# Summit prices

Low-level wage conditions for a peak mount and a feeder ramp.
At the geometry level we can use any feather and offer these
price conditions to clients. We do not specify here which
sale-indexed prices must also be tilers. That's its own
condition: `(prices.reprice u).Tiler`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Wall PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Peak
open Pillar ClockData PeakWidth

variable {R : Roster} {T : Shape R}

abbrev Pillar.Orchard.Prices.reprice {σ τ : Type} {O : Orchard σ} {Q : Counter T τ}
    (p : O.Prices Q) (u : O.Sale) : u.reprice.Prices Q :=
  ⟨p.pigment,p.read,p.depth⟩

namespace Eagle

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
variable {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
variable {Ω : Set (Offset S.n K)}
variable {F G : Face}


structure Barometric (e : Eagle s Ω) (m : Mount T F)
    (f : Feather s F) (P : e.O.Prices m.Q) : Prop where
  mount : m.Good
  paint (v) : P.pigment (m.nominal v) = f.paint v
  wide {w} : 0 ≤ w → 0 < w (.inr ()) → e.O.wide (P.pigment w)
  tiler : P.Tiler

structure Ventures (e : Eagle s Ω) (m : Mount T F)
    (P : e.O.Prices m.Q) {U : Counter T G} (B : e.P.O.Prices U)
    (r : U.Map m.Q) (b : Bool) : Prop where
  ramp : m.IsRamp r
  depth : P.depth = B.depth
  read (d) : P.read (r.fee d) = fun x => B.read d (e.portal b x)
  horiz (v) : total (P.pigment (r.wd v)) = S.clock.bleed (B.pigment v)
  flat (v) : ap (P.pigment (r.wd v)) = 0
  stock {v} : 0 ≤ v → 0 ≤ mx (P.pigment (r.wd v)) ∧ 0 ≤ my (P.pigment (r.wd v))

variable {e : Eagle s Ω} {m : Mount T F} {f : Feather s F}
  {P : e.O.Prices m.Q} {U : Counter T G} {B : e.P.O.Prices U}
  {r : U.Map m.Q} {b : Bool}

lemma Barometric.wide_paint (h : e.Barometric m f P)
    {j : ℝ} (hj : 0 < j) {x : F → ℝ}
    (hx : j • qr m.overhead ≤ x) :
    e.O.wide (f.paint (x,j)) := by
  rw [← h.paint]
  refine h.wide ?_ hj
  rintro (i|_)
  · exact sub_nonneg.mpr (hx i)
  · exact hj.le

lemma Ventures.lane (h : e.Ventures m P B r b) (he : e.Valid)
    (panels : Nonempty S.clock.Panel)
    {v} (hv : 0 ≤ v) (hw : e.P.O.wide (B.pigment v)) :
    ∃ k g, ∀ u, e.Usable u →
      (e.road u b k g).Mixable ∧
      (e.road u b k g).w (B.pigment v) = P.pigment (r.wd v) ∧
      ∀ d, (e.road u b k g).pull (B.read d) = P.read (r.fee d) := by
  obtain ⟨k,g,a⟩ := he.hydrant panels _ hw _ (h.horiz v) (h.flat v)
    (h.stock hv).1 (h.stock hv).2
  exact ⟨k,g, fun u hu => ⟨(a b u hu).1, (a b u hu).2, fun _ => (h.read _).symm⟩⟩

end Eagle
end OAI.NumberTheory.Langlands.LatticeModifications
