module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Sunrise
import OAI.NumberTheory.Langlands.Price.HalfComplete
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! # Clearing payloads by deferred scan -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG Cache

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
    {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
    {f : D.berth.feasible}
    {θ : (x.venue U .direct F m).C ⟶ (D.drawer f).C}

variable [CanvasLaw] [CastLaw] [PackLaw] [Test.RFLaw] [DepositLaw] [DayLaw]
    [ScannerLaw]
variable {q : D.Quartz u} {h : D.Fits b j}
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {Ω : Z}
    {C : Type} [SmallCategory C]
    {a : Row Z (C ⥤ (x.venue U .direct F m).C.Obj)}
    {a' : Row Z (C ⥤ (D.paint.bill.test.Rep D.metal.C).Obj)}

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem Check.clear
    (k : D.Check f θ) {d : D.Pass} {v : D.paidEye}
    (e : ∀ t : sight d,
      Slide.Sunrise (q.glide d h) t v (Slide.surge D.metal) Ω a a') :
    ∃ s : Scanner (D.drawer f).C,
      s.Good ∧ Daylit s Ω (soak θ.rep a) (soak (D.pay f).rep a') := by
  obtain ⟨w⟩ := k.slip
  obtain ⟨t⟩ := h.sight d
  obtain ⟨l, win⟩ := q.mount h k w t v
  refine ⟨_, ?_, (e t).day win.some⟩
  have m : (Slide.fuel D.metal).Good := Metal.pack_good fun _ => D.metal_good.metal
  apply ScannerLaw.good m
  intro z hz
  have pos : z ∈ F.cone.tube := Lab.orthant_tube.mpr hz
  have eq : (north F.plainHead F.rays).route z = z := by
    rw [north_plain, Face.window_route, Face.route_self]; rfl
  have c := l (z := z) pos (by rw [eq]; exact pos)
  rw [eq] at c
  exact ⟨_, _, ((h.license_orth f).stock.inPrint.complete pos).directComplete, c.shows m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
