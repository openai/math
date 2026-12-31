module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.DelayArrow
public import OAI.NumberTheory.Langlands.PaymentCollect
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Ticket legs
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG

variable {ι κ ν η : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν} {P : Lab η}
    {V : Venue M} {W : Venue N} {D : Venue P}
    {p : Route ι κ} {q : Route ι ν} {e : Route ι η}
    {G : V.C ⟶ W.C} {H : W.C ⟶ D.C} {r s : ℝ}

namespace Leg

variable (g : V.Leg W L p q G r)
include g

theorem restrict {e : Route η ι} (s : e.Safe P L) :
    V.Leg W P (p.comp e) (q.comp e) G r :=
  fun _ hz => g (s.maps_closed hz)

theorem base : V.P.Quotes W.P G.obj (p L.base) (q L.base) r :=
  g (L.tube_subset_ctube L.base_mem)

theorem pos : 0 < r := g.base.pos

theorem comp (h : W.Leg D L q e H s) :
    V.Leg D L p e (G ≫ H) (r*s) :=
  fun _ hz => (g hz).comp (h hz)

theorem through {w} (t : W.Through (q L.base) w) :
    V.Through (p L.base) (G.collect r w) :=
  t.collect_quotes g.base

omit g

variable {V W : Venue L} {G : V.C ⟶ W.C}

theorem shows (g : V.Leg W L (.id ι) (.id ι) G r) (v : V.Staffed) (w : W.Staffed) :
    ∀ ⦃z⦄, z ∈ L.tube → G.Shows (V.P.price z) (W.P.price z) r :=
  fun _ hz => (g (L.tube_subset_ctube hz)).shows v.bench w.bench hz hz

theorem of_shows (v : V.Staffed) (w : W.Staffed)
    (g : ∀ ⦃z⦄, z ∈ L.tube → G.Shows (V.P.price z) (W.P.price z) r) :
    V.Leg W L (.id ι) (.id ι) G r :=
  fun _ hz => Chart.Quotes.extend v.bench w.bench continuous_id continuous_id
    L.tube_subset_ctube L.tube_subset_ctube
    (fun _ h => (g h).quotes v.bench w.bench h h) hz

end Leg

namespace License

variable (v : V.License L p)
include v

theorem stock : (V.deferCat L p).Stock v.degree :=
  have := v.localFinite
  have := v.finite
  stock_deferCat v.bench v.safe

variable [BookLaw]

theorem staffed : (V.defer L p).Staffed :=
  ⟨v.localFinite, _, v.stock.inPrint.bench⟩

theorem leg : V.Leg (V.defer L p) L p (.id ι) (V.delay L p) 1 :=
  fun _ hz => quotes_delay v.stock hz

variable {q : V.C.Obj → ℂ} (h : V.Through (p L.base) q)
include h

theorem late : (V.defer L p).Through L.base (V.late L p q) :=
  h.late_through v.stock

theorem collect : (V.delay L p).collect 1 (V.late L p q) = q := by
  rw [DMap.collect_one, h.pull_delay v.stock]

end License

variable [BookLaw] (g : V.Leg W L p q G r) (w : W.License L q)
include g w

theorem Leg.delay :
    V.Leg (W.defer L q) L p (.id ι) (G ≫ W.delay L q) r := by
  simpa only [mul_one] using g.comp w.leg

omit g in
theorem License.collect_comp (G : V.C ⟶ W.C) (r) {y} (h : W.Through (q L.base) y) :
    (G ≫ W.delay L q).collect r (W.late L q y) = G.collect r y := by
  simpa only [mul_one, w.collect h] using
    (w.late h).isCharge.collect_comp G (W.delay L q) r 1

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
