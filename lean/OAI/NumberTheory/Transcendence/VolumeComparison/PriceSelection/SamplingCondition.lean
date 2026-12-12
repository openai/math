module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Probability
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArchProb


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open MeasureTheory Filter PeriodBounds ExactCosts
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped EmbeddingLaw

structure PD (K : Type) [Field K] [NumberField K] (Pkt : Type) where
  V : Set RPlace
  roof : Roof K V
  U : Ultrafilter ℕ
  free : U.toFilter ≤ atTop
  packet : Pkt → Set (K →+* ℂ)
  δ : ℝ
  pos : 0 < δ
  mass : ∀ i, δ ≤ (sky K none).real (packet i)

variable {K : Type} [Field K] [NumberField K] {Pkt : Type} (D : PD K Pkt)

abbrev Token (K : Type) [Field K] (b : ℕ) := (K →+* ℂ) × Thermal (tick b)

abbrev PD.sheet b := D.roof.sheet (tick b) (tick_pos b)

abbrev PD.law b : Measure (Token K b) := (D.sheet b).joint none (D.sheet b).arch

structure Ticket (D : PD K Pkt) (Θ : Type) where
  safe : Pkt → ∀ b, Token K b → Θ → Prop

variable {D} {Θ : Type} (T : Ticket D Θ)

def Ticket.Printed [MeasurableSpace Θ] (μ : Measure Θ) (r : ℝ) : Prop :=
  ∀ i, ∀ᶠ b in D.U, HP ((D.law b).prod μ) (D.δ * r)
    (fun z => z.1.1 ∈ D.packet i → T.safe i b z.1 z.2)

structure Draw (D : PD K Pkt) where
  i : Pkt
  σ : K →+* ℂ
  mem : σ ∈ D.packet i
  price : ∀ b, Thermal (tick b)

def Ticket.Stamped (d : Draw D) (θ : ℕ → Θ) : Prop :=
  ∀ᶠ b in D.U, T.safe d.i b (d.σ, d.price b) (θ b)

def Ticket.Cleared [MeasurableSpace Θ] (μ : Measure Θ) (d : Draw D) (τ : ℝ) : Prop :=
  ∀ᶠ b in D.U, HP μ τ (T.safe d.i b (d.σ, d.price b))

namespace Ticket

def unpack (D : PD K Pkt) (Θ : Type) :
    Ticket D Θ ≃ (Pkt → ∀ b, Token K b → Θ → Prop) :=
  ⟨safe, mk, fun _ => rfl, fun _ => rfl⟩

instance : CompleteLattice (Ticket D Θ) := (unpack D Θ).completeLattice

def unpackOrder (D : PD K Pkt) (Θ : Type) :
    Ticket D Θ ≃o (Pkt → ∀ b, Token K b → Θ → Prop) :=
  ⟨unpack D Θ, Iff.rfl⟩

theorem safe_iInf {ι : Sort*} (f : ι → Ticket D Θ) (i b z θ) :
    (⨅ j, f j).safe i b z θ ↔ ∀ j, (f j).safe i b z θ := by
  change (unpackOrder D Θ) (⨅ j, f j) i b z θ ↔ _
  simp only [map_iInf, iInf_apply, iInf_Prop_eq]
  rfl

variable {T} {S : Ticket D Θ}

theorem safe_inf (i b z θ) :
    (S ⊓ T).safe i b z θ ↔ S.safe i b z θ ∧ T.safe i b z θ := Iff.rfl

theorem safe_top (i b z θ) : (⊤ : Ticket D Θ).safe i b z θ := trivial

theorem le_iff : S ≤ T ↔ ∀ i b z θ, S.safe i b z θ → T.safe i b z θ := Iff.rfl

variable {d : Draw D}

theorem Stamped.mono {θ : ℕ → Θ} (h : S.Stamped d θ) (hle : S ≤ T) : T.Stamped d θ :=
  h.mp (.of_forall fun _ => le_iff.mp hle _ _ _ _)

variable [MeasurableSpace Θ] {μ : Measure Θ} {s t : ℝ}

theorem Printed.weaken (h : S.Printed μ s) (hst : s ≤ t) : S.Printed μ t :=
  fun i => (h i).mono fun _ hp => hp.weaken (mul_le_mul_of_nonneg_left hst D.pos.le)

theorem Cleared.weaken (h : S.Cleared μ d s) (hst : s ≤ t) : S.Cleared μ d t :=
  Filter.Eventually.mono h fun _ hp => hp.weaken hst

variable [IsFiniteMeasure μ]

attribute [local instance] archProb

theorem Cleared.mono (h : S.Cleared μ d s) (hle : S ≤ T) : T.Cleared μ d s :=
  Filter.Eventually.mono h fun _ hp => hp.mono (fun _ => le_iff.mp hle _ _ _ _)

theorem Printed.mono (h : S.Printed μ s) (hle : S ≤ T) : T.Printed μ s :=
  fun i => (h i).mono fun _ hp => hp.mono (fun _ hz ha => hle _ _ _ _ (hz ha))

theorem Printed.top : (⊤ : Ticket D Θ).Printed μ 0 := by
  intro i
  rw [mul_zero]
  exact .of_forall fun _ => HP.of_forall (fun _ _ => trivial) le_rfl

theorem Printed.inf (hs : S.Printed μ s) (ht : T.Printed μ t) :
    (S ⊓ T).Printed μ (s + t) := by
  intro i
  rw [mul_add]
  filter_upwards [hs i, ht i] with b h k
  exact (h.and k).mono fun _ hz ha => ⟨hz.1 ha, hz.2 ha⟩

theorem Printed.iInf {ι : Type*} [Fintype ι] {f : ι → Ticket D Θ} {r : ι → ℝ}
    (h : ∀ j, (f j).Printed μ (r j)) : (⨅ j, f j).Printed μ (∑ j, r j) := by
  intro i
  rw [Finset.mul_sum]
  filter_upwards [eventually_all.mpr (fun j => h j i)] with b hh
  exact (HP.all hh).mono fun _ hz ha => (safe_iInf ..).mpr fun j => hz j ha

end Ticket

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
