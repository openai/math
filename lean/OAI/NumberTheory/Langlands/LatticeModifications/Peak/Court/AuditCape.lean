module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court.AuditSeat
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.FareUtil

/-!
# Licensed venue with a charge affordable at the audit point
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
open Lab Venue

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}

structure Cape (V : Venue M) (L : Lab ι) (p : Route ι κ)
    (x : V.C.Obj → ℂ) (z : ι → ℂ) (k : ℝ) : Prop where
  license : V.License L p
  tube : z ∈ L.tube
  nn : 0 ≤ k
  through : V.Through (p L.base) x
  funds : V.Funds (p z) k x

namespace Cape

variable {z : ι → ℂ} {k : ℝ}

lemma good {V : Venue L} {x : V.C.Obj → ℂ}
    (h : Cape V L (.id ι) x z k) (c : (V.P.price z).Complete) :
    (seat V z x).Good k :=
  ⟨c,h.through.isCharge,h.nn,fun X => by
    change _ ≤ k * (V.P.price z).mass X
    erw [← Price.fare_m, ← h.license.toStaffed.bench.fare_eq h.tube]
    exact h.funds X⟩

variable {V : Venue M} {p : Route ι κ} {x : V.C.Obj → ℂ}

lemma stock (h : Cape V L p x z k) :
    (V.deferCat L p).Stock h.license.toStaffed.degree :=
  have := h.license.finite
  have := h.license.localFinite
  stock_deferCat h.license.toStaffed.bench h.license.safe

variable [BookLaw]

lemma defer (h : Cape V L p x z k) :
    Cape (V.defer L p) L (.id ι) (V.late L p x) z k where
  license :=
    have := h.license.localFinite
    (staffed h.stock.inPrint.bench).here
  tube := h.tube
  nn := h.nn
  through := h.through.late_through h.stock
  funds := h.through.late_funds h.stock (L.tube_subset_ctube h.tube) h.funds

lemma good_defer (h : Cape V L p x z k) :
    (seat (V.defer L p) z (V.late L p x)).Good k :=
  h.defer.good (h.stock.inPrint.complete h.tube)

end Cape

lemma branch_cape {S : Test κ} {b : Branch S L} {D k z}
    (a : b.Audit D) (c : b.Cap z k) (N) (n : N.price.Complete) (f) :
    Cape (Branch.office S N f) L b.route (b.pay N f) z k where
  license :=
    have := a.face
    have := a.source
    (staffed (a.bench N n f)).license a.safe
  tube := c.spot
  nn := c.nonneg
  through :=
    let ⟨_,t⟩ := a.cap
    (t.funds N n f).through (a.charge N n f)
  funds := c.funds N n f

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
