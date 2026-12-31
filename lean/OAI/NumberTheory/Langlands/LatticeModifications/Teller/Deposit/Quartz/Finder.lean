module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.LatticeModifications.Pane

/-! # Turn the echo lamp into a cache scanner -/

public noncomputable section
-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}

variable {f : D.berth.feasible}
  {θ : (x.venue U .direct F m).C ⟶ (D.drawer f).C}

namespace Quartz
variable [DepositLaw] [DayLaw] [CanvasLaw]
variable [PackLaw] [Cache.ScannerLaw] [Test.RFLaw] [CastLaw]

theorem finder (q : D.Quartz u) (h : D.Fits b j)
    (k : D.Check f θ)
    (w : D.Slip f θ) {d : D.Pass} (a : sight d) (v : D.paidEye) :
    (Cache.Scanner.scan _ (q.iris f)).Good ∧ Nonempty (q.Mounted h w a v) := by
  obtain ⟨l,e⟩ := q.mount h k w a v
  have g := Metal.pack_good (U := UFrame.omega) (fun _ => D.metal_good.metal)
  refine ⟨Cache.ScannerLaw.good g ?_, e⟩
  intro z hz
  have z₀ : z ∈ F.cone.tube := Lab.orthant_tube.mpr hz
  have rr : (north F.plainHead F.rays).route z = z := by
    rw [north_plain, Face.window_route, Face.route_self]; rfl
  have glow := l z₀ (by rwa [rr])
  rw [rr] at glow
  exact ⟨_,_,((h.license_orth f).seats .direct z₀).direct trivial,glow.shows g⟩

end Quartz
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
