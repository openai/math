module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base

/-!
# AmbientSpace representatives API

Minor conveniences in the spirit of Schanuel.Microstates.Tightness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

abbrev filt : Filter ℕ := hyperfilter ℕ

lemma filt_le : filt ≤ atTop := Nat.hyperfilter_le_atTop

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]

abbrev Series (A : Arena) (ι : Type) := ∀ n, A (box ι n)

def Holds (f : Series A ι) (x : AmbientSpace A t ι) : Prop := UL.Lim f x.raw

variable {f g : Series A ι} {x y : AmbientSpace A t ι}

lemma holds_rep (x : AmbientSpace A t ι) : Holds x.rep x := UL.lim_rep _

lemma Holds.ul (h : Holds f x) : UL.Lim f x.raw := h

lemma Holds.unique (h : Holds f x) (g : Holds f y) : x = y := h.ul.unique g.ul

lemma Holds.dist (h : Holds f x) (k : Holds g y) :
    Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 (dist x y)) := h.ul.dist k.ul

lemma Holds.near (h : Holds f x) : UL.Near (hyperfilter ℕ) f (zeroSeries A t ι) :=
  h.ul.bounded

lemma holds_form (h : UL.Near (hyperfilter ℕ) f (zeroSeries A t ι)) :
    Holds f (form t f) := by
  erw [form, dite_eq_left h]
  exact h.lim_pt

lemma Holds.form (h : Holds f x) : form t f = x := (holds_form h.near).unique h

lemma Holds.congr (h : Holds f x) (e : ∀ᶠ n in filt, f n = g n) : Holds g x :=
  h.ul.congr e

lemma Holds.congr_dist (h : Holds f x) (e : Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 0)) :
    Holds g x := h.ul.congr_dist e

lemma Holds.zero (h : Holds f x) (k : Holds g x) :
    Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 0) := (dist_self x) ▸ h.dist k

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
