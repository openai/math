module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedSystem

/-!
# Meromorphic transport on amplified completions

Normalized leakage on the full space including slots, its relation with
finite stages, laws, and meromorphic transport bound (*Arithmetic estimates* C.29).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation ShiftedLattice Circuit CAT Supply Filter Topology Matrix
open scoped Kronecker

variable {ι : Type}

variable [InterpolationSystem] {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} [Mask.Full S] {L : Nook (.arch b s p) S}
  {I : L.D → Type 1} {A B : Safe b.arch}

local notation "F" => PriceSystem.arch b s p
local notation "Q" => Whole F L
local notation "R" => Safe b.arch

/-- The leak per output dimension. Laws will hold for Easy matrices. -/
def wLeak (x : Q I A) (y : Q I B) (M : PMat B.post A.post) : ℝ :=
  (((table F L).port I A).prod ((table F L).port I B)).lift
    (fun _ z => sLeak z.1.cell z.2.cell (fun i => M i ⊗ₖ 1)) (x,y)

structure AmplifiedLossRates (M : PMat B.post A.post) : Prop where
  easy : Easy A.post B.post M
  put (t : Tray L.reg I) (x : AuxiliaryCompletion F S (A ◇ t.reg)) (y : AuxiliaryCompletion F S (B ◇ t.reg)) :
    wLeak ((table F L).put t x) ((table F L).put t y) M =
      sLeak x.cell y.cell (fun i => M i ⊗ₖ 1)
  base (x : AuxiliaryCompletion F S A) (y : AuxiliaryCompletion F S B) :
    wLeak ((table F L).base I x) ((table F L).base I y) M = sLeak x.cell y.cell M
  continuous : Continuous (fun z : Q I A × Q I B => wLeak z.1 z.2 M)
  move {J} (f : Rename I J) (x : Q I A) (y : Q I B) :
    wLeak ((table F L).move f x) ((table F L).move f y) M = wLeak x y M
  focus (t : Tray L.reg I)
      (x : Q t.Rest (A ◇ t.reg)) (y : Q t.Rest (B ◇ t.reg)) :
    wLeak ((table F L).focus t x) ((table F L).focus t y) M = wLeak x y (fun i => M i ⊗ₖ 1)

structure AmplifiedLossBound (M : PMat B.post A.post) (x : Q I A) (y : Q I B) : Prop where
  nonneg : 0 ≤ wLeak x y M
  change (x' : Q I A) (y' : Q I B) :
    wLeak x y M ≤ wLeak x' y' M + b.ratio A.bulk B.bulk * gap x x' + gap y' y
  add {N} (hn : Easy A.post B.post N) :
    Easy A.post B.post (M + N) ∧
    wLeak x y (M + N) ≤ wLeak x y M + wLeak x y N
  mul {C : R} (z : Q I C) {N} (hn : Easy B.post C.post N) :
    Easy A.post C.post (fun i => N i * M i) ∧
    wLeak x z (fun i => N i * M i) ≤ b.ratio B.bulk C.bulk * wLeak x y M + wLeak y z N
  lowRank (h : Tendsto (fun i => ((M i).rank : ℝ) / B.dim i) b.U (𝓝 0)) :
    wLeak x y M = 0
  negligible (h : ∀ r, Fare b.climate M r) :
    wLeak x y M = 0
  adjoin {C : R} (z : AuxiliaryCompletion F S C) :
    wLeak ((table F L).adjoin x z) ((table F L).adjoin y z) (fun i => M i ⊗ₖ 1) = wLeak x y M

/-- Tensor a register at origin. -/
def plus (x : Q I A) (B : R) : Q I (A ◇ B) :=
  (table F L).adjoin x (AuxiliaryCompletion.o F S B)

abbrev modes (b : ChargeScale ι) (l : ι → ℕ+) : Safe b.arch :=
  (pmodes b.climate l).safe _

section
variable {J : Type}

/-- Data at lifts, in upstairs frame. -/
def wLift (U V : J → AdmissibleGate A A) (x y : Q I A) : J ⊕ J → Q I A :=
  Sum.elim (fun j => (table F L).gate (U j) x) (fun j => (table F L).gate (V j) y)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

structure Crossing (P : J ⊕ J → Port X) (U V : J → AdmissibleGate A A)
    {l m : ι → ℕ+} (T : TransferMatrix A.post l m) : Prop where
  pos : 0 < widthOf b.climate m
  width : Tendsto (fun i => b.t i * ↑(m i).val) b.U (𝓝 (widthOf b.climate m))
  easy : Easy (A ◇ modes b l).post (A ◇ modes b m).post T
  transport (x y : Q I A) :
    2 * Real.pi * widthOf b.climate m * wLeak (plus x (modes b l)) (plus y (modes b m)) T ≤
      fee P (wLift U V x y) / Nat.card J

end

structure AmplifiedTransferBounds : Prop where
  rates {A B : R} {M} (h : Easy A.post B.post M) : AmplifiedLossRates (I := I) M
  quote {A B : R} {M} (h : Easy A.post B.post M) (x : Q I A) (y : Q I B) : AmplifiedLossBound M x y
  scalar {A B : R} {M} (h : Easy A.post B.post M) {r} (f : Fare b.climate M r)
    {C : R} (z : Q I C) :
    wLeak (plus z A) (plus z B) (fun i => 1 ⊗ₖ M i) ≤ max r 0
  gate {A B : R} (g : AdmissibleGate A B) (h : Easy A.post B.post g.mat) (x : Q I A) (y : Q I B) :
    wLeak x y g.mat = gap ((table F L).gate g x) y
  ferry {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [SurfaceMetric.IsSurface X] [CompactSpace X]
    {J : Type} [Finite J] [Nonempty J] {P : J ⊕ J → Port X} {A : R} {U V : J → AdmissibleGate A A}
    {l m : ι → ℕ+} {T : TransferMatrix A.post l m}
    (h : Passage P (fun j => (U j).toDoor) (fun j => (V j).toDoor) T) :
    Crossing (I := I) P U V T

def AmplifiedTransport : Prop :=
  ∃ _ : InterpolationSystem, ∀ {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b s p) S) (I : L.D → Type 1), AmplifiedTransferBounds (I := I)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

/-! ## Checking MovingCenters from downstairs coefficients

A convenience criterion for reading the statement when the extension
is described using base coordinates. Monodromy descent on the
disks here is direct (upstairs sections in trivialization restrict
to base expressions transformed by the frame-change matrices).
Only germs, only one basic input at a time, no assumptions elsewhere
on descent or monodromy.
-/

open SurfaceMetric Filter Topology

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {J I : Type} [Fintype I] [DecidableEq I] {l m : ℕ}

def PoleTranslation (P : J ⊕ J → Port X) (D : X → ℕ) (δ η : ℂ) (U V : J → Matrix I I ℂ)
    (T : Matrix (I × Fin m) (I × Fin l) ℂ) : Prop :=
  ∀ (a : I) (k : Fin l),
    ∃ (f : I → X → ℂ) (g h : I → ℂ → ℂ),
      (∀ r x, (∀ j, x ≠ MeromorphicJets.place (P (.inl j)) δ) → MeromorphicJets.AtWorst (f r) x (D x)) ∧
      (∀ b, AnalyticAt ℂ (g b) 0) ∧ (∀ b, AnalyticAt ℂ (h b) 0) ∧
      (∀ b (n : Fin m), PowerSeries.coeff n.val (taylorSeries 0 (h b)) = T (b,n) (a,k)) ∧
      (∀ j r, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        f r (MeromorphicJets.place (P (.inl j)) (δ + z)) =
          ∑ b, U j r b * ((if b = a then z ^ ((k.val : ℤ) - l) else 0) + g b z)) ∧
      (∀ j r, ∀ᶠ z in 𝓝 (0 : ℂ),
        f r (MeromorphicJets.place (P (.inr j)) (η + z)) = ∑ b, V j r b * h b z)

theorem PoleTranslation.tender {P : J ⊕ J → Port X} {D δ η} {U V}
    {T : Matrix (I × Fin m) (I × Fin l) ℂ} (h : PoleTranslation P D δ η U V T) :
    MeromorphicJets.MovingCenters P D δ η U V T := by
  intro r a k
  obtain ⟨f,g,h,mr,g0,h0,ht,ip,out⟩ := h a k
  refine ⟨_,mr r,fun j => ⟨fun z => ∑ b, U j r b * g b z, by fun_prop, ?_⟩, fun j => ?_⟩
  · filter_upwards [ip j r] with z hz
    rw [hz]
    simp [mul_add, Finset.sum_add_distrib]
  · refine ⟨?_, fun n => ?_⟩
    · exact (show AnalyticAt ℂ (fun z => ∑ b, V j r b * h b z) 0 from by fun_prop).congr
        (EventuallyEq.symm (out j r))
    · rw [taylorSeries_congr (out j r)]
      rw [taylorSeries_fun_sum (by intros; fun_prop)]
      simp [taylorSeries_const_mul, PowerSeries.coeff_C_mul, ht]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
