module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBounds

/-!
# Accounting at the H.9 widths

More explicit option behind Rebate; ties to C12.
TR.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric Filter _root_.Topology TopologicalSpace

def draft (C D : ℝ) := 2 + |C| + |D|

abbrev depth (C D k : ℝ) := draft C D * k

def tariff (C D : ℝ) := 8 * 2048 * draft C D * (1 + |C|)

abbrev extended {ι : Type} (t : ℕ+) (d : ι → ℕ+) := fun i => t * d i

structure Booked (C D : ℝ) (F : ThermalInput) (η : ℝ) (n : ℕ)
    (t : ℕ+) (d : F.ι → ℕ+) : Prop where
  mill : Mill F (depth C D F.k) d (extended t d)
  band : InBand F η n d
  reach_top :
    Tendsto (fun i => lambda n (F.B i) * extended t d i) F.b.U
      (𝓝 (t * reach F n d))
  ratio : broad F (extended t d) / broad F d = t
  scale : |-D*F.k| ≤ depth C D F.k
  change :
    0 ≤ duty (depth C D F.k) (broad F (extended t d)) ∧
    2 * duty (depth C D F.k) (broad F (extended t d)) / (√2)^n ≤
      changeFee (tariff C D) F.k (reach F n d)
  convert_bill {l p J : ℝ}
      (b : BillSplit (depth C D F.k) (broad F d) (broad F (extended t d)) l p J) :
    Receipt (tariff C D) F.k η n (reach F n d) l J ∧
    t * p / (√2)^n ≤ stake (J / 2^n) (reach F n d)
  area {Ω : Opens ℂ} {a b : ℂ}
      (e : Edges Ω a b C F.k) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (a,b), Seaway Ω z.1 z.2 (depth C D F.k)
  writes {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      (cof : (Ω : Set ℂ)ᶜ.Finite)
      {r : Roof p} {x y : r.T}
      (edge : Edges Ω (r.b x) (r.b y) C F.k)
      (tw : Twins Ω (r.b x) (r.b y) (-D*F.k))
      {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d}
      (h : Written F.C.mood X r x y (fun i => d i) t ρ A) :
    ∃ T : SurfaceEnergy.JetCost.TransferMatrix X.post d (extended t d),
      CrossingLog r x y (-D*F.k) (depth C D F.k) ρ A T

class Broker : Prop where
  pos (C D : ℝ) : 0 < tariff C D
  book (C D : ℝ) {F : ThermalInput} (s : Scale F) {η : ℝ} (he : 0 < η)
      {n d} (hd : Tuned F η n d) (t : ℕ+) (small : (t : ℝ) ≤ C) :
    Booked C D F η n t d

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
