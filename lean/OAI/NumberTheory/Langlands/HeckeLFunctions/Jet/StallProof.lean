module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stall
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.PayMotion
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ED.ChartAccurate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Stall costs
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Trop ED

variable [Division] {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k S]
  {ι : Type} [Fintype ι] {R : Arith} {X : R.Bundle}
  {M : Type} [Ring M] [Algebra k M] {m : Meter k M} {f : S →ₐ[k] M}
  [Algebra K0 k]

namespace Stall.Works

variable {p : Framed k ι S} {s : Stall k S ι X} (h : s.Works p)
include h

theorem on : X.form.On s.ρ :=
  ⟨fun b => Bundle.pole_lt_top.mpr (h.acts b), h.many⟩

theorem charted : s.g.Charted :=
  Gauge.charted h.on h.reads h.based

public theorem rat (W) : Bundle.Rat (s.A W) X (s.g.e W).hom :=
  Bundle.pole_lt_top.mp ((Form.pole_hom_finite ..).mpr (h.charted W))

public theorem rat_pull (W V) (b) : Bundle.Rat (s.A W) (s.A V) (s.pull W V b) :=
  (h.rat W).seq ((h.acts b).seq (h.rat V).inv)

variable {ℓ : TorsionLength R} (full : ℓ.FullTariff)

theorem price (g : s.Takes m f) (D : Trop k S) :
    (Reading.fixed f).price m D = (h.on.lat full.toTariff).alpha D := by
  have := g.priced.regular
  have := g.priced.carries
  have ok := Reading.ok_fixed g.rat
  rw [ok.price_eq, h.on.beta_fixed full.toTariff ok]
  intro b
  rw [g.height, Form.fee, full.full]
  rfl

theorem accurate [R.Coherent] [Division.Laws] [PencilExtension.{0}] :
    p.Accurate (h.on.lat full.toTariff) h.charted.chart := by
  obtain ⟨_,hv,ha⟩ := h.fam
  exact h.charted.accurate ha hv h.on h.reads full

theorem delta (U V) (u v : Sˣ) :
    (h.on.lat full.toTariff).δ
        ((h.on.lat full.toTariff).perm v (h.charted.chart V))
        ((h.on.lat full.toTariff).perm u (h.charted.chart U)) = s.cost U V ↑(v⁻¹ * u) := by
  rw [← LatticeData.δ_perm _ v⁻¹, ← LatticeData.perm_mul, inv_mul_cancel,
    LatticeData.perm_one, ← LatticeData.perm_mul, h.on.delta_perm,
    show R.rank X.gen = 1 from h.rank, div_one]
  set b := (↑(v⁻¹ * u) : S)
  unfold cost
  rw [← full.full]
  congr 1
  have e := ℓ.pole_reframe (Bundle.form (s.A U)) (Bundle.form (s.A V)) (s.g.e U) (s.g.e V)
    (s.pull U V b)
  unfold pull at e
  simp only [Mor.seq_assoc, IsoA.inv_hom_seq, IsoA.inv_hom, Mor.seq_aid] at e
  exact e

end Stall.Works

variable [HavePricing] [Division.Laws] [PencilExtension.{0}] [Forms.Points k]
  [Forms.Points.FramesAPI k] [Forms.Points.HeightAPI k]

/-- Carry a bound on sheet differences into a bound by lift cost. -/
public theorem sweeps_pay {R' : Arith} [R.Coherent] [R'.Coherent] {X' : R'.Bundle}
    {d : ℕ} {s : Stall k S (Spread d) X} {t : Stall k S (Spread d) X'}
    {p : Framed k (Spread d) S} {D : Trop k S} {m' : Meter k M} {B : ℝ}
    {I : ℕ → Width (Spread d) → ℝ}
    (hs : s.Works p) (ht : t.Works p)
    (gs : s.Takes m f) (gt : t.Takes m' f)
    (h : ∀ n, 0 < n → Sweeps s t (span B n) (I n))
    (hD : Forms.Phi.SquareLift (tag p) D)
    (flow : ∀ {L : Type} [Lattice L] [Nonempty L] (r : LatticeData k S L), Flows r) :
    RunPays B I ((Reading.fixed f).price m |D| + (Reading.fixed f).price m' |D|) := by
  intro c
  obtain ⟨T⟩ := toll c hs.many hD
  obtain ⟨_,q⟩ := HavePricing.full R
  obtain ⟨_,r⟩ := HavePricing.full R'
  rw [hs.price q gs, ht.price r gt]
  apply slides_pay T (flow _) (hs.accurate q) (flow _) (ht.accurate r)
  intro n hn U V u v
  rw [hs.delta q, ht.delta r]
  exact h n hn U V _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
