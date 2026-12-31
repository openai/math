module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# Trigger colors for toric lag ledgers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

structure Dial.After (d e : S.Dial) (r : S.Leg → ℝ) : Prop where
  color : e.color = S.clock.shift r d.color
  power : e.power = d.power
  extra (i) : e.extra i = d.extra i + S.clock.extend r i

private lemma dial_after (u : S.clock.Color) (r : S.Leg → ℝ) (v : S.clock.Variant) :
    (S.dial u v).After (S.dial (S.clock.shift r u) v) r := by
  simp only [dial, ClockData.variantColor_shift, ClockData.variantScalar_shift]
  cases S.clock.variantScalar u v with
  | none => exact ⟨rfl, rfl, fun _ => rfl⟩
  | some s =>
    obtain ⟨j,t⟩ := s
    simp only [Option.map_some]
    refine ⟨rfl, rfl, fun i => ?_⟩
    dsimp
    split
    · subst i; rfl
    · rfl

private lemma dial_after_first {u : S.clock.Color} (h : u ∈ closure {u | S.clock.Basic u})
    (v : S.clock.Variant) (i : S.Leg) : u (S.clock.first (.inl i)) ≤ (S.dial u v).t₁ i := by
  have hc : (S.dial u v).color = S.clock.variantColor u v := by
    simp only [dial]
    split <;> rfl
  unfold Dial.t₁
  rw [hc]
  set jump := S.clock.onset (.inl i)
  set first := S.clock.first (.inl i)
  have hcv : Continuous fun t => S.clock.variantColor t v jump :=
    (continuous_apply _).comp (S.clock.continuous_variantColor _)
  refine closure_minimal ?_ (isClosed_le (continuous_apply first) hcv) h
  rintro t (ht : S.clock.Basic t)
  obtain ⟨k,-,hk,-⟩ := S.clock.leg_variant_sandwich t v i jump.2
  exact le_trans (ht.mono _ |>.monotone (show first.2 ≤ k from Nat.zero_le _)) hk

namespace Ledger

variable {p : Nat.Primes} {l : S.Scope p} {J : Type}

def shear (L : S.Ledger J) (T : l.Stop J) (i : S.Leg) : ℝ :=
  L.time T.x i - T.k i * logP p

structure Times (L : S.Ledger J) (T : l.Stop J) (u f : S.clock.Color) : Prop where
  reads : L.reads T
  folded : f = S.clock.shift (L.shear T) u
  closed : f ∈ closure {f | Ordered p T.a T.s f}

def Trimmed (L : S.Ledger J) (u : S.clock.Color) : Prop :=
  ∀ i, L.packet i = none → shutter ≤ u (S.clock.first (.inl i))

variable [HaveKinematics] {L : S.Ledger J} {T : l.Stop J} {u f : S.clock.Color}

lemma Times.atDial (h : L.Times T u f) (v : S.clock.Variant) :
    L.At T (S.dial u v) (S.dial f v) := by
  have e : (S.dial u v).After (S.dial f v) (L.shear T) :=
    h.folded.symm ▸ dial_after u _ v
  have ringy : ∀ i x, x + L.time T.x i = x + L.shear T i + T.k i * logP p :=
    fun i x ↦ by simp [shear, add_assoc]
  exact {
    reads := h.reads
    ready := (l.kinematics.sorted h.closed v).toReady
    t₁ i := by unfold Dial.t₁; rw [e.color]; exact ringy _ _
    t₂ i := by unfold Dial.t₂; rw [e.color]; exact ringy _ _
    t₃ i := by unfold Dial.t₃; rw [e.color]; exact ringy _ _
    power i := by rw [e.power]
    extra i _ := by rw [e.extra]; exact ringy _ _
  }

lemma Times.staticDial (h : L.Times T u f) (low : L.Trimmed u) (v : S.clock.Variant) :
    L.Static (S.dial u v) := by
  have atD := h.atDial v
  have sorted := l.kinematics.sorted h.closed v
  have closed : f ∈ closure {f | S.clock.Basic f} :=
    closure_mono (fun _ hf => hf.1.basic) h.closed
  have first (i) (hi : L.packet i = none) : shutter ≤ (S.dial u v).t₁ i := by
    apply (low i hi).trans
    have first_eq : f (S.clock.first (.inl i)) = u (S.clock.first (.inl i)) + (L.time T.x i -
        T.k i * logP p) := by rw [h.folded]; rfl
    linarith only [first_eq, dial_after_first closed v i, atD.t₁ i]
  exact {
    t₁ := first
    t₂ i hi := by linarith only [first i hi, sorted.mid i, atD.t₁ i, atD.t₂ i]
    t₃ i hi := by linarith only [first i hi, sorted.leg i, atD.t₁ i, atD.t₃ i]
    extra i hi pos := by
      have hl : (S.dial f v).t₁ i ≤ (S.dial f v).extra (.inl i) :=
        sorted.late (.inl i) (by rw [← atD.power i]; exact pos.ne')
      linarith only [first i hi, hl, atD.t₁ i, atD.extra i pos]
  }

end Ledger
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
