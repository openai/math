module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourCode
public import OAI.NumberTheory.Langlands.LatticeModifications.CoDual
public import OAI.NumberTheory.Langlands.LatticeModifications.MerShift
import OAI.NumberTheory.Langlands.LatticeModifications.Step.PitchShift
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Moves

Operations on edges preserving voltage up to scale: duality,
permuting factors and twisting by Frobenius.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr
variable {p : Nat.Primes} {n : ℕ} {E L σ : Type} {W : World} {F : Fuel}
  {X : Sheet p} {r b : ℝ}
open _root_.OAI.NumberTheory.Langlands.Witt

lemma Sheet.Analytic.shift {g : X.Pt → Mer p n E} (h : X.Analytic g) (τ : E≃E) (k : ℤ) :
    X.Analytic fun z => Gauge.merF τ k (g z) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨Gauge.merF τ k m, fun z => ?_⟩
  beta_reduce
  rw [← hm]
  exact Gauge.map_merF ..

lemma Sheet.Analytic.dual {g : X.Pt → Mer p n E} (h : X.Analytic g) :
    X.Analytic fun z => Gauge.coDual (g z) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨Gauge.coDual m, fun z => by rw [Gauge.map_coDual, hm]⟩

namespace Move

variable (τ : E≃E) (k : ℤ)

def shift : Move p n E where
  post x := ⟨x.step.map τ, x.tag.F k, x.src.merF τ k, x.dst.merF τ k,
    Gauge.merF τ k x.mer⟩
  lat := Coset.merF τ k
  rate := (p.val : ℝ) ^ k
  nn := by positivity
  src x := rfl
  dst x := rfl
  key h := congrArg (Step.map τ) h
  good h := by
    rw [mul_comm]
    exact ⟨h.modifies.merF τ k, h.renders.merF τ k, h.clean.merF τ k⟩
  volt h := by exact (h.renders.sound h.modifies).voltage_merF τ k
  link h := by
    rw [mul_comm]
    exact ⟨congrArg (Step.map τ) h.step, congrArg (·.F k) h.tag,
      congrArg (Coset.merF τ k) h.src, congrArg (Coset.merF τ k) h.dst, h.twin.merF τ k⟩
  lit h := ⟨fun z w => congrArg (Step.map τ) (h.step z w),
    fun z w => congrArg (·.F k) (h.tag z w), h.mer.shift τ k⟩
  gleam h := by
    obtain ⟨g, hg, e⟩ := h
    refine ⟨fun z => Gauge.intF τ k (g z), ?_, fun z => ?_⟩
    · simpa [Gauge.merF_of] using hg.shift τ k
    · rw [← Coset.merF_mk, e]; rfl

def dual : Move p n E where
  post x := ⟨x.step.rev, x.tag, x.src.coDual, x.dst.coDual, Gauge.coDual x.mer⟩
  lat := Coset.coDual
  rate := 1
  nn := zero_le_one
  src x := rfl
  dst x := rfl
  key h := congrArg Step.rev h
  good h := by rw [mul_one]; exact ⟨h.modifies.coDual, h.renders.coDual, h.clean.coDual⟩
  volt h := by
    rw [one_mul]
    exact (h.renders.sound h.modifies).voltage_coDual h.clean.balanced
  link h := by
    rw [mul_one]
    exact ⟨congrArg Step.rev h.step, h.tag, congrArg Coset.coDual h.src,
      congrArg Coset.coDual h.dst, h.twin.coDual⟩
  lit h := ⟨fun z w => congrArg Step.rev (h.step z w), h.tag, h.mer.dual⟩
  gleam h := by
    obtain ⟨g, hg, e⟩ := h
    refine ⟨fun z => Gauge.coDual (g z), ?_, fun z => ?_⟩
    · simpa [Gauge.map_coDual] using hg.dual
    · rw [← Coset.coDual_mk, e]; rfl

abbrev twist (k : ℤ) : Move p n E := shift (Equiv.refl _) k

end Move

namespace Code

variable (C : Code p n E σ L) (a : Move p n E)

def map : Code p n E σ L := ⟨fun i => (C.lane i).map a, C.order⟩

lemma ask_map (φ) : (C.map a).ask φ = a.rate * C.ask φ := by
  simp [ask, map, Route.ask_map, tally.mul]

lemma Walk.map {x u v} (h : C.Walk x u v) :
    (C.map a).Walk x (a.lat ∘ u) (a.lat ∘ v) :=
  fun i => (h i).map a

end Code

structure Fuel.Bounds (G F : Fuel) (c : ℝ) : Prop where
  count : G.k ≤ F.k
  core : c * G.core ≤ F.core
  slow : c * G.slow ≤ F.slow

lemma Code.License.map {C : Code p n E σ L} {N : ℕ} {G : Fuel}
    (lic : C.License G N) (a : Move p n E) (bd : G.Bounds F a.rate) :
    (C.map a).License F N where
  nodup := lic.nodup
  full := lic.full
  size := by
    simpa [Code.map, Route.size_map] using lic.size.trans bd.count
  rate := by
    simp only [Code.map, Route.rate_map, tally.mul]
    exact (mul_le_mul_of_nonneg_left lic.rate a.nn).trans bd.core
  slow := by
    simp only [Code.map, Route.map, Move.comp, tally.mul]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left lic.slow a.nn).trans bd.slow

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
