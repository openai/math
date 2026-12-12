module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakage

/-!
# Principal-part passage to a leakage bill

Rectangular Taylor frames over covers for *Arithmetic estimates* and *p-adic Schanuel*.
Common form with moving endpoints (the two-hole bill is at the **limiting** centers),
uniform over arbitrary cloud multiplicities (compact-wise frame bounds).
Assume comparable mode lengths, of order reciprocal price.
Costs here before replica normalization (`reach` in Rebate includes that normalization).

TR; This follows SchwarzBounds and JetCost (C12).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric SurfaceEnergy SurfaceEnergy.JetCost Filter _root_.Topology TopologicalSpace
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT
open scoped Kronecker

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}

variable (F : ThermalInput)

abbrev broad (d : F.ι → ℕ+) := widthOf (waters F).thermalScale d

structure Mill (L : ℝ) (d m : F.ι → ℕ+) : Prop where
  one : 1 ≤ L
  left : Sized (waters F).thermalScale d
  right : Sized (waters F).thermalScale m
  le : ∀ᶠ i in F.b.U, (d i : ℕ) ≤ m i

abbrev rigging (d : F.ι → ℕ+) := pmodes (waters F).thermalScale d

abbrev Rope (d m : F.ι → ℕ+) :=
  PMat (rigging F m) (rigging F d)

variable {F} {L : ℝ} {X : Safe F.C.mood}
variable {d m : F.ι → ℕ+}

/-- Map on modes alone. -/
abbrev tie (X : Safe F.C.mood) (A : Rope F d m) :
    TransferMatrix X.post d m :=
  fun i => onModes (X i) (A i)

def duty (L v : ℝ) := 1024*L*v

/-- Controlled scalar-mode cost (Fare applies to positive leak via C12). -/
structure Load (r : ℝ) (A : Rope F d m) : Prop where
  left : Sized (waters F).thermalScale d
  right : Sized (waters F).thermalScale m
  nonneg : 0 ≤ r
  fare : Fare (waters F) A r

structure Ropework (F : ThermalInput) (L : ℝ) (d m : F.ι → ℕ+) : Prop where
  scale (z : F.ι → ℂ) (h : ∀ᶠ i in F.b.U, Shallow L (z i)) :
    Load (duty L (broad F m)) (show Rope F d d from fun i => stretch (d i) (z i)) ∧
    Load (duty L (broad F m)) (show Rope F d d from fun i => stretch (d i) ((z i)⁻¹))
  translate (z : F.ι → ℂ) (h : ∀ᶠ i in F.b.U, ‖z i‖ ≤ Real.exp L) :
    Load (duty L (broad F m)) (show Rope F d m from fun i => translateMat (m i) (d i) (z i)) ∧
    Load (duty L (broad F m)) (show Rope F m d from fun i => translateMat (d i) (m i) (z i))

structure CrossingLog (r : Roof p) (x y : r.T) (l L : ℝ) (ρ : Labels X r)
    (A : Bridge X d) (T : TransferMatrix X.post d m) : Prop where
  finite : (Ω : Set ℂ)ᶜ.Finite
  mill : Mill F L d m
  twins : Twins Ω (r.b x) (r.b y) l
  scale : |l| ≤ L
  maps :
    ∃ (b : Badge r) (u v : F.ι → r.T),
      Tendsto u F.b.U (𝓝 x) ∧ Tendsto v F.b.U (𝓝 y) ∧ ∀ᶠ i in F.b.U,
      Seaway Ω (r.b (u i)) (r.b (v i)) L ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (f : r.T → Matrix (X i) V ℂ) (g : r.T → Matrix V (X i) ℂ)
        (h : Helm),
        h.Safe L ∧ b.Covers (fun γ => (ρ γ i).pmat ℂ) f g ∧
        A i = piloted r (u i) (v i) (d i) (m i) f g h ∧
        T i = passageJet r (u i) (v i) (d i) (m i) f g l

structure Waybill (r : Roof p) (x y : r.T) (l L : ℝ) (ρ : Labels X r)
    (A : Bridge X d) (T : TransferMatrix X.post d m) : Prop where
  mill : Mill F L d m
  passage : Passage (r.duo x y l) (hands ρ) (hands ρ) T
  principal : Fare (waters F) T (duty L (broad F m))
  fare : Fare (waters F) A (4096*L*broad F m)
  factor : ∃ (P : Rope F d d) (Q : Rope F m d),
    Load (duty L (broad F m)) P ∧ Load (duty L (broad F m)) Q ∧
    ∀ᶠ i in F.b.U, A i = tie X Q i * T i * tie X P i

/-- Two costs: the actual intermediate principal-part leakage
(output length with width v; count per input mode via v/w),
and a translation term (twice the scalar-mode rate). -/
structure BillSplit (L w v leak pp tab : ℝ) : Prop where
  nonneg : 0 ≤ leak
  pp_nonneg : 0 ≤ pp
  fee_nonneg : 0 ≤ tab
  principal : v / w * pp ≤ stake tab w
  cost : leak ≤ v / w * pp + 2 * duty L v

section
variable [InterpolationSystem]

structure Freight (r : ℝ) (A : Rope F d m) : Prop where
  easy : Easy (rigging F d) (rigging F m) A
  bound {X : Safe F.C.mood} {a : LocusState (waters F) X.post} (ha : Ample a) :
    sLeak (tow a d) (tow a m) (tie X A) ≤ r
  aid {X : Safe F.C.mood} {Z}
      {a : LocusState (waters F) (X.post ◇ Z)} (ha : Ample a) :
    sLeak (showModes a d) (showModes a m) (fun i => tie X A i ⊗ₖ 1) ≤ r

structure Splitter (r : Roof p) (x y : r.T) (l L : ℝ) (ρ : Labels X r)
    (A : Bridge X d) (T : TransferMatrix X.post d m) : Prop where
  easy : Easy (Joint X d) (Joint X d) A
  easyT : Easy (Joint X d) (Joint X m) T
  bound {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
      {loc : Y → LocusState (waters F) X.post} (host : Hosted loc)
      {a b : LocusState (waters F) X.post} (ha : Ample a) (hb : Ample b)
      {f g : deck r.b → Y}
      (hf : ∀ γ, loc (f γ) = run (X := LocusState (waters F)) (hands ρ γ) a) (hg : ∀ γ, loc (g γ) = run (X := LocusState (waters F)) (hands ρ γ) b) :
    BillSplit L (broad F d) (broad F m)
      (sLeak (tow a d) (tow b d) A)
      (sLeak (tow a d) (tow b m) T)
      (r.tab x y l f g)
  aid {Z} {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
      {loc : Y → LocusState (waters F) (X.post ◇ Z)} (host : Hosted loc)
      {a b : LocusState (waters F) (X.post ◇ Z)} (ha : Ample a) (hb : Ample b)
      {f g : deck r.b → Y}
      (hf : ∀ γ, loc (f γ) = run (X := LocusState (waters F)) (hands ρ γ ⨷ idG) a)
      (hg : ∀ γ, loc (g γ) = run (X := LocusState (waters F)) (hands ρ γ ⨷ idG) b) :
    BillSplit L (broad F d) (broad F m)
      (sLeak (showModes a d) (showModes b d) (fun i => A i ⊗ₖ 1))
      (sLeak (showModes a d) (showModes b m) (fun i => T i ⊗ₖ 1))
      (r.tab x y l f g)

end

class Piermaster : Prop where
  ropes {F : ThermalInput} {L : ℝ} {d m : F.ι → ℕ+} (h : Mill F L d m) :
    Ropework F L d m
  waybill {F : ThermalInput} {L : ℝ} {d m : F.ι → ℕ+}
      {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      {r : Roof p} {x y : r.T} {l : ℝ} {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d} {T : TransferMatrix X.post d m}
      (h : CrossingLog r x y l L ρ A T) :
    Waybill r x y l L ρ A T

class Purser : Prop where
  load [InterpolationSystem] {F : ThermalInput} {d m : F.ι → ℕ+} {A : Rope F d m} {r : ℝ}
      (h : Load r A) :
    Freight r A
  split [InterpolationSystem] {F : ThermalInput} {L : ℝ} {d m : F.ι → ℕ+}
      {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      {r : Roof p} {x y : r.T} {l : ℝ} {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d} {T : TransferMatrix X.post d m}
      (h : Waybill r x y l L ρ A T) :
    Splitter r x y l L ρ A T

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
