module

public import OAI.NumberTheory.Transcendence.Modularity.Residual
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Attached
public import OAI.NumberTheory.Transcendence.Modularity.Delta
public import OAI.NumberTheory.Transcendence.Modularity.Tester
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff

/-!
# Residual packet traces

Criterion and algebra of trace integrality and nilpotence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open IsLocalRing

namespace tester

variable {p : Primes} {I : Type*} (O : Type*) [CommRing O] [Algebra O (OBar p)]
    (r : I → GR GQ (OBar p))

/-- Ideal testing smallness in every entry. Also useful before restricting
to a finite tester, without knowing locality. -/
def tiny : Ideal (tester O r) :=
  ⨅ i, Ideal.comap (eval O r i) (maximalIdeal (OBar p))

theorem mem_tiny {x : tester O r} :
    x ∈ tiny O r ↔ ∀ i, eval O r i x ∈ maximalIdeal (OBar p) := by
  simp [tiny]

end tester

namespace Pat

variable {p : Primes} {u : ℕ} {J : Type}
variable (F : CoeffField p) (L : ℕ → ℕ) (Q : Finset Primes)

/-- Diamond characters. -/
abbrev DChar (p : Primes) (u : ℕ) (J : Type) := Delta p u J →* Qpbar p

variable {I : Type}

/-- Integral trace assertion for a packet family `r` and multiplicities `μ`.
Contains a nilpotence rate `L` after inserting Galois gap factors.
Crucially this can be uniform in `Q` even when `r` and the tester algebra are not. -/
def HasTrace (r : I → GR GQ (OBar p)) (μ : DChar p u J → I → ℕ) : Prop :=
  ∃ τ : tester (integers F) r →ₗ[(integers F)] Lambda p u J (integers F),
    (∀ χ x, Lambda.eval χ (τ x) =
      ∑ᶠ i, (2 : Qpbar p) * μ χ i * (tester.eval (integers F) r i x : Qpbar p)) ∧
    ∀ b n x, x ∈ tester.tiny (integers F) r ^ (L b * n) →
      τ ((∏ q ∈ Q, tester.gap (integers F) r q) ^ n * x) ∈ Lambda.ideal b ^ n

/-- Type indexing the universal residual family. -/
abbrev Rows (ρ : Res p) := {e : Entry // e.Residual ρ}

/-- Keep multiplicity for weights in w. -/
def rowsMult (ρ : Res p) (w : Finset (ℕ × ℕ)) (m : Entry → ℕ) (i : Rows ρ) : ℕ :=
  if (i.1.m, i.1.i) ∈ w then m i.1 else 0

/-- Trace assertion on the whole residual tester. -/
structure RowTrace (ρ : Res p) (μ : DChar p u J → Rows ρ → ℕ) : Prop where
  finite (χ) : (Function.support (μ χ)).Finite
  hasTrace (r : Rows ρ → GR GQ (OBar p)) : (∀ i : Rows ρ, i.1.Attached ρ (r i)) →
    HasTrace F L Q r μ

/-- Trace assertion for finite weights. -/
def Traces (ρ : Res p) (w : Finset (ℕ × ℕ)) (μ : DChar p u J → Entry → ℕ) : Prop :=
  RowTrace F L Q ρ (fun χ => rowsMult ρ w (μ χ))

section Algebra

variable {F L Q}
variable {ρ : Res p}

namespace RowTrace

theorem zero : RowTrace (u := u) (J := J) F L Q ρ 0 :=
  ⟨fun χ => by simp, fun r _ => ⟨0, by simp, by simp⟩⟩

variable {μ ν δ : DChar p u J → Rows ρ → ℕ}

theorem mono (h : RowTrace F L Q ρ μ) {L' : ℕ → ℕ} (le : L ≤ L') :
    RowTrace F L' Q ρ μ := by
  refine ⟨h.finite, fun r hr => ?_⟩
  obtain ⟨τ, hf, hn⟩ := h.hasTrace r hr
  exact ⟨τ, hf, fun b n x hx => hn b n x (Ideal.pow_le_pow_right
    (Nat.mul_le_mul_right n (le b)) hx)⟩

private theorem weight_add {ι : Type} {c d : ι → ℕ} (hc : (Function.support c).Finite)
    (hd : (Function.support d).Finite) (z : ι → Qpbar p) :
    ∑ᶠ i, (2 : Qpbar p) * (c + d) i * z i =
      ∑ᶠ i, (2 : Qpbar p) * c i * z i + ∑ᶠ i, (2 : Qpbar p) * d i * z i := by
  simp only [Pi.add_apply, Nat.cast_add, mul_add, add_mul]
  apply finsum_add_distrib
  · exact hc.subset (fun i h hi => h (by simp [hi]))
  · exact hd.subset (fun i h hi => h (by simp [hi]))

theorem add (h : RowTrace F L Q ρ μ) (k : RowTrace F L Q ρ ν) :
    RowTrace F L Q ρ (μ + ν) := by
  refine ⟨fun χ => ((h.finite χ).union (k.finite χ)).subset
    (Function.support_add _ _), fun r hr => ?_⟩
  obtain ⟨τ, hf, hn⟩ := h.hasTrace r hr
  obtain ⟨τ', kf, kn⟩ := k.hasTrace r hr
  refine ⟨τ + τ', fun χ x => ?_, fun b n x hx => add_mem (hn b n x hx) (kn b n x hx)⟩
  rw [LinearMap.add_apply, map_add, hf, kf]
  exact (weight_add (h.finite χ) (k.finite χ) _).symm

theorem left (h : RowTrace F L Q ρ (μ + ν)) (k : RowTrace F L Q ρ ν) :
    RowTrace F L Q ρ μ := by
  have hm χ : (Function.support (μ χ)).Finite := (h.finite χ).subset (by
    intro i hi hi'
    simp only [Pi.add_apply, add_eq_zero] at hi'
    exact hi hi'.1)
  refine ⟨hm, fun r hr => ?_⟩
  obtain ⟨τ, hf, hn⟩ := h.hasTrace r hr
  obtain ⟨τ', kf, kn⟩ := k.hasTrace r hr
  refine ⟨τ - τ', fun χ x => ?_, fun b n x hx => sub_mem (hn b n x hx) (kn b n x hx)⟩
  rw [LinearMap.sub_apply, map_sub, hf, kf, sub_eq_iff_eq_add]
  exact weight_add (hm χ) (k.finite χ) _

end RowTrace

namespace Traces

variable {w : Finset (ℕ × ℕ)} {μ ν δ : DChar p u J → Entry → ℕ}

theorem zero : Traces (u := u) (J := J) F L Q ρ w 0 := by
  unfold Traces
  convert (RowTrace.zero (ρ := ρ) (F := F) (L := L) (Q := Q) (u := u) (J := J)) using 1
  funext χ i; simp [rowsMult]

theorem mono (h : Traces F L Q ρ w μ) {L' : ℕ → ℕ} (le : L ≤ L') :
    Traces F L' Q ρ w μ :=
  RowTrace.mono h le

theorem congr (h : Traces F L Q ρ w μ)
    (he : ∀ χ (e : Entry), e.Residual ρ → (e.m,e.i) ∈ w → μ χ e = ν χ e) :
    Traces F L Q ρ w ν := by
  unfold Traces at *
  convert h using 1
  funext χ i
  unfold rowsMult
  split
  · exact (he χ i.1 i.2 ‹_›).symm
  · rfl

private theorem rows_add (a b : DChar p u J → Entry → ℕ) :
    (fun χ => rowsMult ρ w ((a+b) χ)) =
      (fun χ => rowsMult ρ w (a χ)) + (fun χ => rowsMult ρ w (b χ)) := by
  funext χ i
  simp only [rowsMult, Pi.add_apply]
  split <;> simp

theorem add (h : Traces F L Q ρ w μ) (k : Traces F L Q ρ w ν) :
    Traces F L Q ρ w (μ + ν) := by
  rw [Traces, rows_add]
  exact RowTrace.add h k

theorem sub (h : Traces F L Q ρ w μ) (k : Traces F L Q ρ w ν)
    (he : ∀ χ (e : Entry), e.Residual ρ → (e.m,e.i) ∈ w → μ χ e = δ χ e + ν χ e) :
    Traces F L Q ρ w δ := by
  have hh := h.congr (ν := δ + ν) he
  rw [Traces, rows_add] at hh
  exact hh.left k

theorem mul (h : Traces F L Q ρ w μ) (n : ℕ) :
    Traces F L Q ρ w (fun χ e => n * μ χ e) := by
  induction n with
  | zero =>
    apply Traces.zero.congr
    simp
  | succ n ih =>
    apply (ih.add h).congr
    simp [Nat.succ_mul]

theorem of_singletons (h : ∀ k ∈ w, Traces F L Q ρ {k} μ) :
    Traces F L Q ρ w μ := by
  induction w using Finset.induction_on with
  | empty =>
    apply Traces.zero.congr
    simp
  | @insert k w hk ih =>
    have hh := RowTrace.add (h k (Finset.mem_insert_self ..))
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))
    unfold Traces
    convert hh using 1
    funext χ i
    simp only [Pi.add_apply, rowsMult, Finset.mem_insert, Finset.mem_singleton]
    by_cases hi : (i.val.m, i.val.i) = k
    · simp [hi, hk]
    · simp [hi]

end Traces
end Algebra

end Pat
end OAI.NumberTheory.Transcendence.Modularity
