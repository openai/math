module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Loss

/-!
# Vertical discrepancies

Global symbolic meaning of loss: any meter with symbol semantics
evaluates loss by a global vertical polynomial, **the same**
one for all meters.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Ordnance Lab Filter
open scoped NNRat

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {q : Counter S σ}

namespace Ordnance

/-- `L` is an associated reading of symbols. E.g., evaluation of
that symbol as differential operator on the Euler polynomial,
followed by any linear readout on polynomials. -/
def Meter.Symbols (u : Meter q) (L : q.desk.Poly →ₗ[ℂ] ℂ) :=
  ∀ ⦃s t a⦄, q.dir.Eligible s → q.dir.Eligible t →
    q.desk.Blend s t 1 (q.desk.whole a) → u.eval s - u.eval t = L a

theorem Interval.loss_vertical {m : Interval} {F : Meter q → ℂ} (h : F ∈ m.loss q) :
    ∃ a ∈ q.desk.vertical, ∀ (u : Meter q) (L), u.Symbols L → F u = L a := by
  have z : ∃ a ∈ q.desk.vertical, ∀ (u : Meter q) (L), u.Symbols L → 0 = L a :=
    ⟨0, q.desk.vertical.zero_mem, fun _ _ _ => (map_zero _).symm⟩
  by_cases e : m = wall
  swap
  · rw [loss_bot e,Submodule.mem_bot] at h
    rw [h]; exact z
  subst m
  induction h using Submodule.span_induction with
  | zero => exact z
  | mem _ h =>
    obtain ⟨s,t,hs,ht,d,rfl⟩ := h
    obtain ⟨a,i,b⟩ := d
    simp only [ratio,one_mul]
    exact ⟨a,i,fun _ _ h => h hs ht b⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,ha,wa⟩ := i
    obtain ⟨b,hb,wb⟩ := j
    exact ⟨a+b, q.desk.vertical.add_mem ha hb, fun u L h => by
      rw [Pi.add_apply,map_add,wa u L h,wb u L h]⟩
  | smul c _ _ i =>
    obtain ⟨a,ha,wa⟩ := i
    exact ⟨c • a,(q.desk.vertical.restrictScalars ℂ).smul_mem c ha,fun u L h => by
      rw [Pi.smul_apply,map_smul,wa u L h]⟩

theorem Meter.no_loss {m : Interval} {F : Meter q → ℂ} (h : F ∈ m.loss q)
    (u : Meter q) {L} (g : u.Symbols L) (k : ∀ a ∈ q.desk.vertical, L a = 0) : F u = 0 := by
  obtain ⟨a,i,w⟩ := Interval.loss_vertical h
  exact (w u _ g).trans (k _ i)

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
