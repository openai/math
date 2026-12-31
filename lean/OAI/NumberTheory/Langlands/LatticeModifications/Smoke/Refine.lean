module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Edges

/-! Modeling even on given windows, via common battery -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A
local notation "S" => e.z.act
local notation "Δ" => U.rankedDiagT f.H

variable {X Y Z : (U.ranked (fun _ => f.W.C)).cat}

variable {e}

/-- Pad a window on the right. -/
abbrev Window.pad (w : Window e X) {d} (u : IsoA (F (tUnit _)) (F d)) : Window e X :=
  ⟨_,w.slot.trans ((A).addIso u _)⟩

variable {w : Window e X} {v : Window e Y} {g : Mor X Y}

private lemma pad_trace {d} {u : IsoA (F (tUnit _)) (F d)}
    {r : PYear (w.pad u).x (v.pad u).x}
    (h : (F).map ((P).map _ _ r) =
      (A).openR u (w.slot.inv ≫ₐ g ≫ₐ v.slot.hom)) :
    Trace (w.pad u) (v.pad u) g r := by
  rw [Trace,h]
  simp [Window.pad,Active.openR,Mor.seq_assoc]

lemma Trace.pad {r} (h : Trace w v g r) {d} (u : IsoA (F (tUnit _)) (F d)) :
    Trace (w.pad u) (v.pad u) g (fun i => r i ▷ₐ d.rep i) := by
  apply pad_trace
  unfold Trace at h
  rw [h,IsoA.inv_hom_seq,(A).openR_passive]
  exact congrArg _ ((P).map_whiskerRight ..)

/-- Any countable list of desired arrows on pairs of windows. -/
lemma padded [U.CI] [Countable K] {X Y : K → (Q).cat}
    (w : ∀ k, Window e (X k)) (v : ∀ k, Window e (Y k)) (g : ∀ k, Mor (X k) (Y k)) :
    ∃ (d : Cell f U) (u : d.Annual), ∀ k, ∃ r,
      Trace ((w k).pad (d.paid e u)) ((v k).pad (d.paid e u)) (g k) r := by
  choose a ha using fun k =>
    e.step.map_surjective _ _ ((w k).slot.inv ≫ₐ g k ≫ₐ (v k).slot.hom)
  obtain ⟨d,u,h⟩ := opens (x := fun k => (w k).x) (y := fun k => (v k).x) a
  refine ⟨d,u,fun k => ?_⟩
  obtain ⟨r,hr⟩ := h k
  exact ⟨r,pad_trace (by rw [← ha k]; exact hr.step e)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
