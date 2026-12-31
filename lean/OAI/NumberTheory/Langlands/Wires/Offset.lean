module

public import OAI.CategoryTheory.Langlands.Powrs
public import OAI.NumberTheory.Langlands.Wires.Tau
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.Right
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Wires.ThroughBasic
import Mathlib.Tactic.Linarith

/-!
# Delay in Laurent matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Wires
open scoped Ac
open Depths CategoryTheory.Langlands.Powrs

universe u
variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
variable (W : Wires N C)
variable {X Y Z : N} {s t : ℝ}

abbrev LM (X Y : N) := Mor (inCat (W.wire X)) (inCat (W.wire Y))

def Offset (x : W.LM X Y) (s : ℝ) : Prop :=
  ∃ f : W.Mat X Y, x = mono s f

variable {W} {x y : W.LM X Y}

lemma Offset.seq {z : W.LM Y Z} (h : W.Offset x s) (k : W.Offset z t) :
    W.Offset (x ≫ₐ z) (s+t) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨_, mono_seq ..⟩

lemma Offset.le (h : W.Offset x s) (ht : t ≤ s) : W.Offset x t := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨_, mono_shift ht f⟩

lemma Offset.add (h : W.Offset x s) (k : W.Offset y s) : W.Offset (x+y) s := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨_, (mono_add ..).symm⟩

variable (W)

lemma period_scalar (s : ℝ) (X : N) : W.Period (W.scalar s X) s where
  reaches d := by rw [coeff_scalar, tau_range]
  delay := by rw [delay_iff le_rfl, coeff_scalar, tau_range]
  rank := rfl

lemma mono_inj (t : ℝ) {f g : W.Mat X Y} :
    mono t f = mono t g ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨d,_,_,e⟩ := mono_eq h
  exact (W.period_scalar (d+t) X).reaches.cancel e

lemma offset_mono [W.Rich] (f : W.Mat X Y) (s t : ℝ) :
    W.Offset (mono t f) s ↔ W.Delay f (s-t) := by
  rcases le_total t s with hs|hs
  · constructor
    · rintro ⟨g,e⟩
      rw [mono_shift hs, W.mono_inj] at e
      rw [e]
      change W.Delay (W.scalar _ X ≫ₐ _) _
      rw [W.scalar_seq]
      rw [delay_iff le_rfl, coeff_seq, coeff_scalar, Mor.range_seq, ← tau_range]
      exact Mor.push_le_range ..
    · intro hf
      obtain ⟨g,rfl⟩ := (W.period_scalar (s-t) X).factor_left hf
      exact ⟨g, (mono_shift hs g).symm⟩
  · exact iff_of_true ⟨_, mono_shift hs f⟩ (delay_nonpos (sub_nonpos.mpr hs))

open Filter Topology in
lemma delay_closed {f : W.Mat X Y} {s : ℝ}
    (h : ∀ t < s, W.Delay f t) : W.Delay f s := by
  let l t := len C (W.eval s Y) - max (min t s) 0 * W.rank Y
  have ub t (ht : t < s) : (len C).rk (W.coeff f s) ≤ l t := by
    unfold l
    rw [← W.h_eval, ← (len C).sb_D_add_h (W.eval s Y) t, add_sub_cancel_right]
    exact (len C).sb_mono ((delay_iff ht.le).mp (h t ht))
  have c : Continuous l := continuous_const.sub
    (((continuous_id'.min continuous_const).max continuous_const).mul continuous_const)
  have a : (len C).rk (W.coeff f s) ≤ l s := by
    apply ge_of_tendsto (show Tendsto l (𝓝[<] s) (𝓝 (l s)) from
      c.continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] using ub
  have ls : l s = 0 := by unfold l; rw [len_eval, min_self, sub_self]
  exact (len_faithful C).rk_eq_zero.mp ((a.trans ls.le).antisymm ((len C).rk_nonneg _))

lemma offset_closed [W.Rich] {x : W.LM X Y} {s : ℝ}
    (h : ∀ t < s, W.Offset x t) : W.Offset x s := by
  obtain ⟨u,f,rfl⟩ := as_mono x
  rw [offset_mono]
  apply W.delay_closed
  intro t ht
  simpa only [offset_mono, add_sub_cancel_right] using h (t+u) (by linarith)

end OAI.NumberTheory.Langlands.Wires
