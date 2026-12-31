module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Density
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Tape
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic

/-!
# Optics via a gain

An optic is a cut split by every slot-pair decomposition and every marker.
Taking greatest optimizer of a gain-minus-rank, if gain is additive on these
decompositions, yields another optic.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Meter (Binary)

namespace Delta.Gain

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {f : L → ℝ}

theorem binary_opt (hf : Gain f) {a b x y} (hd : Disjoint a b) (hs : Split f a b)
    (hx : Binary a b x) (hy : Binary a b y) (hxy : x ≤ y) (r : ℝ) :
    Binary a b (opt f x y r) ∧ opt f x y r ⊓ a = opt f (x ⊓ a) (y ⊓ a) r := by
  let u := opt f (x ⊓ a) (y ⊓ a) r
  let v := opt f (x ⊓ b) (y ⊓ b) r
  have ha : x ⊓ a ≤ y ⊓ a := inf_le_inf_right a hxy
  have hb : x ⊓ b ≤ y ⊓ b := inf_le_inf_right b hxy
  have h := hf.opt_sup (hd.mono inf_le_right inf_le_right)
    (hf.split_mono hd hs inf_le_right inf_le_right) ha hb r
  rw [hx, hy] at h
  change opt f x y r = u ⊔ v at h
  have hu : u ≤ a := (hf.opt_mem ha r).2.trans inf_le_right
  have hv : v ≤ b := (hf.opt_mem hb r).2.trans inf_le_right
  rw [h, Binary, sup_inf_assoc_of_le _ hu, (hd.symm.mono_left hv).eq_bot, sup_bot_eq]
  refine ⟨?_, rfl⟩
  exact le_antisymm (sup_le le_sup_left inf_le_left)
    (sup_le le_sup_left ((le_inf le_sup_right hv).trans le_sup_right))

end Delta.Gain

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

namespace SlotTape

theorem optic_bot (t : SlotTape R L X) : t.Optic ⊥ where
  split _ := by simp
  splits _ _ _ := by simp

theorem Valid.optic_top (v : t.Valid P U σ) : t.Optic ⊤ where
  split _ _ h := by rw [top_inf_eq, top_inf_eq, v.partners_top h]
  splits hb := by rw [top_inf_eq, ← v.carrier hb]; apply PMeter.splits_carrier

variable [LengthComplete R.G]
open Delta (Gain Split opt)

structure Optical (t : SlotTape R L X) (f : t.base.Cut → ℝ) : Prop extends Gain f where
  pair {B C : Box L} : Partners t.width B C → Delta.Split f (t.slot B) (t.slot C)
  cell {B : Box L} {s : Set X} : B.mass < t.width → MeasurableSet s →
    Delta.Split f ((t.mark B).cell s) ((t.mark B).cell sᶜ)

namespace Optical

variable {f g : t.base.Cut → ℝ}

theorem zero : t.Optical fun _ => 0 where
  toGain := Gain.zero
  pair _ := (add_zero _).symm
  cell _ _ := (add_zero _).symm

theorem add (hf : t.Optical f) (hg : t.Optical g) : t.Optical fun x => f x + g x where
  toGain := hf.toGain.add hg.toGain
  pair h := by rw [Delta.Split, hf.pair h, hg.pair h, add_add_add_comm]
  cell h hs := by rw [Delta.Split, hf.cell h hs, hg.cell h hs, add_add_add_comm]

theorem mul (hf : t.Optical f) {c : ℝ} (hc : 0 ≤ c) : t.Optical fun x => c * f x where
  toGain := hf.toGain.mul hc
  pair h := by rw [Delta.Split, hf.pair h, mul_add]
  cell h hs := by rw [Delta.Split, hf.cell h hs, mul_add]

theorem sum {ι : Type*} {s : Finset ι} {F : ι → t.base.Cut → ℝ}
    (h : ∀ i ∈ s, t.Optical (F i)) : t.Optical fun x => ∑ i ∈ s, F i x where
  toGain := Gain.sum fun i hi => (h i hi).toGain
  pair hp := (Finset.sum_congr rfl (fun i hi => (h i hi).pair hp)).trans
    Finset.sum_add_distrib
  cell hb hs := (Finset.sum_congr rfl (fun i hi => (h i hi).cell hb hs)).trans
    Finset.sum_add_distrib

variable (hf : t.Optical f) (v : t.Valid P U σ) {I J : t.base.Cut}
include hf v

theorem exists_split (hb : B.mass < t.width) {s} (hs : MeasurableSet s) :
    ∃ V, IsCompl ((t.mark B).cell s) V ∧ Delta.Split f ((t.mark B).cell s) V := by
  obtain ⟨C,h⟩ := exists_partner hb
  let x := (t.mark B).cell s
  let y := (t.mark B).cell sᶜ
  have hxy : x ⊔ y = t.slot B := ((t.mark B).cell_sup_compl hs).trans (v.carrier hb)
  have hd := v.partners_disjoint h
  use y ⊔ t.slot C
  refine ⟨⟨?_, codisjoint_iff.mpr ?_⟩, ?_⟩
  · apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rw [← ((t.mark B).cell_disjoint_compl hs).eq_bot]
    apply le_inf inf_le_left
    have he : (y ⊔ t.slot C) ⊓ t.slot B = y := by
      rw [sup_inf_assoc_of_le _ (show y ≤ t.slot B from v.cell_le hb _),
        hd.symm.eq_bot, sup_bot_eq]
    exact (le_inf inf_le_right (inf_le_left.trans (v.cell_le hb _))).trans he.le
  · rw [← sup_assoc, hxy, v.partners_top h]
  · rw [Delta.Split, hf.split_mono hd (hf.pair h) (show y ≤ _ from v.cell_le hb _) le_rfl,
      ← add_assoc, ← hf.cell hb hs, ← sup_assoc, hxy, hf.pair h]

theorem opt_slot (hi : t.Optic I) (hj : t.Optic J) (hij : I ≤ J) (r : ℝ)
    (hb : B.mass < t.width) :
    opt f I J r ⊓ t.slot B = opt f (I ⊓ t.slot B) (J ⊓ t.slot B) r := by
  obtain ⟨C,h⟩ := exists_partner hb
  exact (hf.binary_opt (v.partners_disjoint h) (hf.pair h) (hi.split h) (hj.split h) hij r).2

theorem optic_opt (hi : t.Optic I) (hj : t.Optic J) (hij : I ≤ J) (r : ℝ) :
    t.Optic (opt f I J r) where
  split _ _ h := (hf.binary_opt (v.partners_disjoint h) (hf.pair h)
    (hi.split h) (hj.split h) hij r).1
  splits {B} hb s hs := by
    rw [hf.opt_slot v hi hj hij _ hb]
    exact (hf.binary_opt ((t.mark B).cell_disjoint_compl hs) (hf.cell hb hs)
      (hi.splits hb s hs) (hj.splits hb s hs) (inf_le_inf_right _ hij) r).1

end Optical
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
