module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.SkyCost

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.Serre.AbelBasic

/-! Full cost via representatives; exact additivity on short objects. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} (g : Fog I)

lemma beat_raw_map (X : g.sky) (n : ℕ) :
    g.F.map (beat (raw g) n X) = beat g.τ n (g.F X) :=
  map_iter g.F _ _

lemma out_F {X : g.sky} {n} (h : AOut g n X) : Out g.τ n (g.F X) := by
  rw [Out, ← beat_raw_map]
  have hv : ∀ᶠ i in g.U.f, (beat (raw g) n X).coord i = 0 := by
    filter_upwards [h] with i hi
    exact (beat_raw g n X i).trans hi
  exact g.map_eq_zero hv

lemma fee_F {X : g.sky} {n} (h : AOut g n X) : fee g (g.F X) = fullCost g X := by
  induction n generalizing X with
  | zero =>
    have z : aid (g.F X) = 0 := by simpa [Out] using out_F g h
    rw [fee_zero g z, fullCost_zero g]
    filter_upwards [h] with i hi
    simpa [Out] using hi
  | succ n ih =>
    obtain ⟨e⟩ := range_comparison g.exact ((raw g).app X)
    rw [fee_next, fullCost_next g X (g.tendsto_cost X), ← ih h.next]
    exact congrArg (_ + ·) (fee_iso g e).symm

variable {X Y Z : g.world} {n : ℕ}

lemma repr_out (h : Out g.τ n X) :
    ∃ (x : g.sky), Out (raw g) n x ∧ Nonempty (IsoA (g.F x) X) := by
  let f := beat (raw g) n (g.repr X)
  refine ⟨f.range.quot, out_quot .., ?_⟩
  have ex : ExactA f f.range.proj := ExactA.iff_range.mpr (Sb.ker_proj _).symm
  have m := (g.exact.map_exact ex).monic_iff.mpr ((beat_raw_map g _ _).trans h)
  exact ⟨(m.isIso (g.exact.map_epic (Sb.proj_epic _))).iso.symm⟩

omit [Serre.Available.{0}] in
lemma short_mid {C : Ac} [Abel C] {X Y Z Y' : C} {f : Mor X Y} {k : Mor Y Z}
    (h : ShortExactA f k) (e : IsoA Y' Y) :
    ShortExactA (f ≫ₐ e.inv) (e.hom ≫ₐ k) := by
  refine ⟨h.monic.seq e.inv_monic, ?_, e.hom_epic.seq h.epic⟩
  intro y
  rw [Mor.seq_apply, h.exact]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by simp⟩

lemma fee_ses {f : Mor X Y} {k : Mor Y Z} (h : ShortExactA f k) (hy : Out g.τ n Y) :
    fee g Y = fee g X + fee g Z := by
  obtain ⟨y, h', ⟨e⟩⟩ := repr_out g hy
  obtain ⟨U, a, b, _⟩ := g.quo.lift_short (short_mid h e)
  change IsoA (g.F _) X at a
  change IsoA (g.F _) Z at b
  rw [← fee_iso g e, ← fee_iso g a, ← fee_iso g b,
    fee_F g (aOut_of_out g h'), fee_F g (aOut_of_out g (h'.sub U.incl_monic)),
    fee_F g (aOut_of_out g (h'.quot U.proj_epic))]
  exact fullCost_ses g U.short

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
