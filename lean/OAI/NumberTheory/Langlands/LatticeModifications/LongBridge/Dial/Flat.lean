module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Tick

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pass
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Admissible (flat) ambient objects and thick cuts in them. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

abbrev slab (X : g.world) (s : ℝ) := (d.τ s X).range

structure Flat (X : g.world) : Prop where
  valid : d.Valid
  fin : g.Finite X
  deep : ∀ s t, (d.τ t X).ker ≤ d.slab X s

def Thick (S : Sb X) : Prop :=
  ∃ t, d.slab X t ≤ S

lemma slab_nonpos (hs : s ≤ 0) (X) : d.slab X s = ⊤ :=
  letI := d.worldTau; Pass.slab_nonpos X hs

lemma slab_add (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    d.slab X (s+t) = (d.τ t X).push (d.slab X s) :=
  letI := d.worldTau; Pass.slab_add X hs ht

lemma slab_mono (h : s ≤ t) (X) : d.slab X t ≤ d.slab X s :=
  letI := d.worldTau; Pass.slab_mono X h

lemma slab_push (f : Mor X Y) (s : ℝ) :
    f.push (d.slab X s) = (d.τ s Y).push f.range := by
  rw [slab, ← Mor.range_seq, natural, Mor.range_seq]

lemma slab_sends (f : Mor X Y) (s : ℝ) :
    f.push (d.slab X s) ≤ d.slab Y s := by
  rw [slab_push, ← Mor.range_seq]
  exact Mor.range_seq_le _ _

lemma push_le_self (S : Sb X) (s : ℝ) : (d.τ s X).push S ≤ S := by
  nth_rw 1 [← S.range_incl]
  rw [← Mor.range_seq, ← natural]
  exact (Mor.range_seq_le _ _).trans S.range_incl.le

lemma slab_le_iff {S : Sb X} :
    d.slab X s ≤ S ↔ d.τ s S.quot = 0 := by
  calc
    _ ↔ d.τ s X ≫ₐ S.proj = 0 := by rw [← Mor.range_le_ker_iff, Sb.ker_proj]
    _ ↔ _ := by rw [natural, ← S.proj_epic.cancel (g' := 0), Mor.seq_zero]

lemma thick_slab (X) (s) : d.Thick (d.slab X s) := ⟨_,le_rfl⟩

lemma thick_top (X) : d.Thick (⊤ : Sb X) := ⟨0,le_top⟩

variable {d} {S T : Sb X}

lemma Thick.ge (h : d.Thick S) (r : ℝ) : ∃ t ≥ r, d.slab X t ≤ S := by
  obtain ⟨t,ht⟩ := h
  exact ⟨_, le_max_left r t, (d.slab_mono (le_max_right r t) X).trans ht⟩

lemma Thick.mono (h : d.Thick S) (hst : S ≤ T) : d.Thick T :=
  h.imp fun _ k => k.trans hst

lemma Thick.inf (h : d.Thick S) (k : d.Thick T) : d.Thick (S ⊓ T) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht, h₂⟩ := k.ge s
  exact ⟨t, le_inf ((d.slab_mono ht X).trans hs) h₂⟩

lemma Thick.pull (h : d.Thick S) (f : Mor Y X) : d.Thick (f.pull S) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun x hx => ht (d.slab_sends f t (show f x ∈ _ from ⟨_, hx, rfl⟩))⟩

lemma Thick.tick (h : d.Thick S) (ht : 0 ≤ t) : d.Thick ((d.τ t X).push S) := by
  obtain ⟨s, hs, h₁⟩ := h.ge 0
  use s+t
  rw [d.slab_add hs ht]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_, h₁ hx, rfl⟩

lemma Flat.ker_le (hx : d.Flat X) (h : d.Thick S) (t) :
    (d.τ t X).ker ≤ S := by
  obtain ⟨_, hs⟩ := h
  exact (hx.deep _ _).trans hs

lemma Flat.short (hx : d.Flat X) (h : d.Thick S) : d.Short S.quot := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨n, hn⟩ := hx.valid.exists_mul t
  refine ⟨hx.fin.quot S.proj_epic, n, ?_⟩
  rw [Out, hx.valid.beat_eq, ← slab_le_iff]
  exact (d.slab_mono hn X).trans ht

lemma Flat.leave (hx : d.Flat X) {f : Mor Y X} (m : f.Monic)
    (h : d.Thick f.range) : d.Flat Y := by
  refine ⟨hx.valid, hx.fin.sub m, ?_⟩
  intro s t y hy
  rcases le_total s 0 with hs|hs
  · rw [d.slab_nonpos hs]; trivial
  have hy' : f y ∈ (d.τ t X).ker := by
    rw [Mor.mem_ker] at *
    rw [← natural_apply, hy, Mor.map_zero]
  have := hx.ker_le (h.tick hs) t hy'
  rw [← slab_push] at this
  obtain ⟨y',hy',ey⟩ := this
  rwa [← m ey]

lemma Flat.sub (hx : d.Flat X) (h : d.Thick S) : d.Flat S.obj :=
  hx.leave S.incl_monic (by rwa [Sb.range_incl])

lemma Flat.iso (hx : d.Flat X) (e : IsoA X Y) : d.Flat Y :=
  hx.leave e.inv_monic (by rw [e.inv_epic.range]; exact d.thick_top _)

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
