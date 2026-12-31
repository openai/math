module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.AbelLength

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.FeeExact
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! Short objects in the fog. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I}

structure Short (d : Dial g) (X : g.world) : Prop where
  fin : g.Finite X
  bound : ∃ n, Out g.τ n X

variable {d : Dial g} {X Y : g.world}

lemma Short.sub (h : d.Short X) {f : Mor Y X} (m : f.Monic) : d.Short Y := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨h.fin.sub m, n, hn.sub m⟩

lemma Short.quot (h : d.Short X) {f : Mor X Y} (e : f.Epic) : d.Short Y := by
  obtain ⟨n, hn⟩ := h.bound
  exact ⟨h.fin.quot e, n, hn.quot e⟩

lemma Short.bip (h : d.Short X) (k : d.Short Y) : d.Short (bip X Y) := by
  obtain ⟨m, hm⟩ := h.bound
  obtain ⟨n, hn⟩ := k.bound
  refine ⟨?_, max m n, (hm.mono (le_max_left ..)).bip (hn.mono (le_max_right ..))⟩
  unfold Fog.Finite
  rw [g.ν_bip]
  exact ENNReal.add_ne_top.mpr ⟨h.fin, k.fin⟩

lemma Short.fee_fin (h : d.Short X) : fee g X ≠ ⊤ := by
  obtain ⟨n, hn⟩ := h.bound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h.fin) (fee_le g hn)

variable (d)

lemma short_zero : d.Short 0 := by
  refine ⟨?_, 0, ?_⟩
  · rw [Fog.Finite, g.ν_zero]; exact ENNReal.zero_ne_top
  · rw [Out, Pulse.zero]
    exact Mor.aid_zero _

def stock : FullSub g.world where
  mem := d.Short
  zero := d.short_zero
  add := Short.bip

instance : d.stock.Stable :=
  FullSub.stable_of_chosen _ (fun _ hx _ => Short.sub hx (Sb.incl_monic _))
    (fun _ _ hy => Short.quot hy (Sb.proj_epic _))

/-- Heart through short layers in this wheel. -/
abbrev D := d.stock.cat
abbrev ι : AF d.D g.world := d.stock.incl

lemma exact : d.ι.Exact := d.stock.incl_exact
lemma short (X : d.D) : d.Short (d.ι X) := X.2

instance : Measured d.D where
  len := {
    toFun X := (fee g (d.ι X)).toReal
    zero := by
      change (fee g 0).toReal = 0
      rw [fee_zero g (Mor.aid_zero _), ENNReal.toReal_zero]
    add {X Y Z _ _} h := by
      obtain ⟨_, hn⟩ := (d.short Y).bound
      rw [fee_ses g (d.exact h) hn, ENNReal.toReal_add (d.short X).fee_fin (d.short Z).fee_fin]
    nonneg _ := ENNReal.toReal_nonneg
  }
  faithful := by
    intro X h
    change (fee g (d.ι X)).toReal = 0 at h
    have h₁ : fee g (d.ι X) = 0 := by
      rw [← ENNReal.ofReal_toReal (d.short X).fee_fin, h, ENNReal.ofReal_zero]
    exact (g.ν_eq_zero _).mp (le_antisymm ((ν_le_fee _ _).trans h₁.le) bot_le)

lemma len_eq (X : d.D) : len _ X = (fee g (d.ι X)).toReal := rfl

lemma ofReal_len (X : d.D) : ENNReal.ofReal (len _ X) = fee g (d.ι X) :=
  ENNReal.ofReal_toReal (d.short X).fee_fin

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
