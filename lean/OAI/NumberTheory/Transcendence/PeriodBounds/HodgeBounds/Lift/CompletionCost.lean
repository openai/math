module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplifiedTransport

/-!
# The split bill on completed data

TR. especially Foil's berth and AmplifiedTransport.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric SurfaceEnergy SurfaceEnergy.JetCost TopologicalSpace
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT

variable {F : ThermalInput}
variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}

section
variable {r : Roof p} {X : Safe F.C.mood} {d m : F.ι → ℕ+}

/-- Extend permutations by identity. -/
def addDeck (Z : Safe F.C.mood) (ρ : Labels X r) : Labels (X ◇ Z) r :=
  fun γ i => (ρ γ i).prodCongr (Equiv.refl _)

/-- As JetCost.berth (component version). -/
def outrig (Z : Safe F.C.mood) (T : TransferMatrix X.post d m) :
    TransferMatrix (X ◇ Z).post d m :=
  fun i => Matrix.of fun j k =>
    if j.1.2 = k.1.2 then T i (j.1.1,j.2) (k.1.1,k.2) else 0

end

section
variable [InterpolationSystem] {M : Mask (Safe F.C.mood)} [Mask.Full M]
  (N : Nook F.C M) (I : N.D → Type 1)

structure HighSeas : Prop where
  load {d m : F.ι → ℕ+} {A : Rope F d m} {c : ℝ} (h : Load c A)
      {X : Safe F.C.mood} (a : Whole F.C N I X) :
    wLeak (plus a (modes F.b d)) (plus a (modes F.b m)) (tie X A) ≤ c
  split {d m : F.ι → ℕ+}
      {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      {r : Roof p} {x y : r.T} {l L : ℝ} {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d} {T : TransferMatrix X.post d m}
      (h : Waybill r x y l L ρ A T) (a b : Whole F.C N I X) :
    BillSplit L (broad F d) (broad F m)
      (wLeak (plus a (modes F.b d)) (plus b (modes F.b d)) A)
      (wLeak (plus a (modes F.b d)) (plus b (modes F.b m)) T)
      (r.tab x y l
        (fun γ => (table F.C N).gate (AdmissibleGate.perm (ρ γ)) a)
        (fun γ => (table F.C N).gate (AdmissibleGate.perm (ρ γ)) b))

end

class Outrigger : Prop where
  extend {F : ThermalInput} {d m : F.ι → ℕ+}
      {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      {r : Roof p} {x y : r.T} {l L : ℝ} {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d} {T : TransferMatrix X.post d m}
      (h : Waybill r x y l L ρ A T) (Z : Safe F.C.mood) :
    Waybill r x y l L (addDeck Z ρ) (outrig Z A) (outrig Z T)
  high [InterpolationSystem] {F : ThermalInput} {M : Mask (Safe F.C.mood)} [Mask.Full M]
      (N : Nook F.C M) (I : N.D → Type 1) :
    HighSeas N I

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
