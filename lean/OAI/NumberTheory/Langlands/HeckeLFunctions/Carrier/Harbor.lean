module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Conclusion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Power
import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Radical
import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Start

/-! Results in a power-detector setting, for any mosaic; in a form
also allowing identification with the detector's Umbra for witnessed axes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms Pairing
open TopologicalSpace
open scoped Ac

variable {n : ℕ}
  {k : Type} [Field k] [Points k]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Dock T k}

/-- The Carrier results, including calibration for all `Power.works` witnesses. -/
structure Harbor (m : Metering D.U.K) (u : Aim D) (n : ℕ) : Prop extends D.Power m n where
  priced :
    letI := ready.studio.laws
    Priced D.U.W
  imprints : m.Imprints
  carries (M : Mosaic T n) (C : Fan.Chart T n) (v : (D.venue M C).Valid) (a : v.hall.Action) :
    letI := ready.studio.laws
    a.Law → (v.colors a).Valid → a.axes.Sharp m →
      ∃ r : Rail (v.colors a) m, Report ready.toValid u M r.plane

variable {m : Metering D.U.K} {u : Aim D}

theorem Harbor.exists_report (h : Harbor m u n) (M : Mosaic T n) :
    letI := h.ready.studio.laws
    ∃ P, Report h.ready.toValid u M P := by
  obtain ⟨v, a, l, sc, _, s⟩ := h.works M h.chart.some
  obtain ⟨_, e⟩ := h.carries M _ v a l sc.colors s
  exact ⟨_, e⟩

theorem harbor [Points.HeightAPI k] [Points.AccessAPI k]
    [SeparableSpace D.U.K.H] [T.ProductLaws] [D.U.W.Laws]
    (hn : 0 < n) (pw : D.Power m n)
    (s : D.U.F.WireStable D.U.K.meter)
    (an : m.Anchors) (mv : m.Moves)
    (fit : ∀ {R : CommAlgCat.{0} k} (μ : R →ₐ[k] D.U.m.R) x,
      m.vmap μ x = u (D.U.K.meter.v D.U.m μ x))
    {f : D.U.G.Z → T.Z} (g : Gale u f) :
    Harbor m u n where
  toPower := pw
  priced := wires pw.ready.studio.good an.valid.play ⟨an.valid.regular, an.valid.total⟩
  imprints := an.imprints
  carries M C v a l c sharp := by
    obtain ⟨r⟩ := start c l.law an.valid u fit
    have p := r.validPlane
    exact ⟨r, r.report p (r.system p hn mv an.imprints)
      (r.door l p pw.ready.toValid u s fit) g an.imprints sharp⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
