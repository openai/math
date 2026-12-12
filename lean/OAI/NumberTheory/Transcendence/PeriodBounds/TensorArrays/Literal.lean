module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TagTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeEquivalence
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts

/-!
# Literal semantics and retagging

Passing to normalized volumes absorbs the small costs, including
the requested o(1) tolerance on charged log norms (which needn't
decay at any prescribed rate). Factor this tolerance off by shifting
the target a bit first; apply closure using the bounded relative dimension
of the target register.

Includes adaptations (modified code) from
Schanuel.Presentation.ColumnCost, Schanuel.Presentation.SumTransfer, PadicSchanuel.Lattices.ColumnCosts,
and PeriodBounds.OperatorBounds.LatticeEquivalence, PeriodBounds.OperatorBounds.Admissibility, PeriodBounds.OperatorBounds.ModelData.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Filter Matrix

lemma TensorArrays.full_value (f : ValuationType) (s : ℝ) : ∃ c : ℂ, f.v c = Real.exp s := by
  cases f
  · exact ⟨(Real.exp s : ℝ), Complex.norm_of_nonneg (Real.exp_pos _).le⟩
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.surj s

namespace TensorArrays

section

variable {f : ValuationType} {a b : PortLayout} {E : Matrix b.port a.port ℂ} {m : ℕ} {t L : ℝ}

lemma Fleck.low (h : Fleck f a b E 1) (t : ℝ) :
    f.Low t a b E 0 := by
  refine .intro le_rfl ?_ (by simpa using h.onOp)
  change TP (b.bank.prod a.bank) _ _
  rw [← PortLayout.prod_bank]
  exact (h.pure.map wall).tp

lemma Speckle.low (h : Speckle f a b E m 1) (ht : 0 < t) :
    f.Low t a b E (fuel t a b m) := by
  obtain ⟨S,h,rfl⟩ := h
  have k (i) := (h i).low t
  rcases m with _|m
  · simp [fuel]
    cases f
    · exact Cost.zero ..
    · exact ValuedColumnCost.zero ..
  · cases f
    · simpa [bits,fuel] using! Cost.sum ht k
    · simpa [bits,fuel] using! ValuedColumnCost.sum ht k

lemma Speckle.normalize (h : Speckle f a b E m L) (hp : 0 < L)
    {c : ℂ} (hc : f.v c = L) :
    Speckle f a b (c⁻¹ • E) m 1 := by
  obtain ⟨S,h,rfl⟩ := h
  rw [Finset.smul_sum]
  exact ⟨_,fun i => ((h i).smul _).mono (by rw [map_inv₀, hc, inv_mul_cancel₀ hp.ne']),rfl⟩

end

variable {ι : Type}

lemma logb_nat_nonneg (n : ℕ) : 0 ≤ Real.logb 2 n := by
  simpa [bits] using bits_nonneg (Fin n)

lemma fuel_mild {b : ChargeScale ι} {m n : ι → PortLayout} {k : ι → ℕ}
    (hm : Cap b.U (fun i => (m i).rad / b.eps i))
    (hn : Cap b.U (fun i => (n i).rad / b.eps i))
    (hk : b.Polyn k) :
    b.Mild (fun i => fuel (b.t i) (m i) (n i) (k i) / b.eps i) := by
  have hi : b.Mild (fun i => Real.log (k i)) := by
    have pos : ∀ᶠ i in b.U, 0 < max (k i) 1 := .of_forall fun i => by omega
    refine ((hk.max (.const _)).mild_log pos).of_le (fun i => ?_)
    cases k i <;> simp
  have hb : b.Mild (fun i => Real.logb 2 (k i)) := by
    simpa only [Real.logb, div_eq_inv_mul] using hi.const_mul (show 0 ≤ (Real.log 2)⁻¹ by positivity)
  have ht : b.Mild (fun i => b.t i / b.eps i) :=
    (b.mild_const 1).of_le fun i => (div_le_one (b.eps_pos i)).mpr (b.t_le i)
  simp only [fuel]
  simp_rw [← div_mul_eq_mul_div _ _ (Real.logb _ _)]
  simp only [add_div, mul_div_assoc,
    ← max_div_div_right (b.eps_pos _).le]
  exact (((hm.mild.max hn.mild).const_mul (by norm_num)).add ht).mul hb (fun _ => logb_nat_nonneg _)

end TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

variable {ι : Type} [Hot] (C : PriceSystem ι) {d : Bulk ι} {X Y : Frame ι}

namespace Scroll

open TensorArrays

/-- A cheap sum-of-products realization on solutions gives an arrow.
Both count and witness can depend on the tolerance. -/
theorem arrow_speckle (p : Scroll C.mood d X) (q : Scroll C.mood d Y)
    {M : Mats Y X} {s : ℝ}
    (h : ∀ r, s < r → ∃ k : ι → ℕ, C.Polyn k ∧ ∀ᶠ i in C.U, ∃ E,
      Speckle C.fire (p.pp i).portLayout (q.pp i).portLayout E (k i) (Real.exp (r / C.t i)) ∧
      (p.pp i).Action (q.pp i) (M i) E) :
    (p.lat C).Arrow (ShiftedLattice.shift (q.lat C) s) M := by
  refine AmbientLattice.Arrow.of_shift q.dim fun z hz => ?_
  rw [shift_shift]
  obtain ⟨k,hk,h⟩ := h _ ((lt_add_iff_pos_right _).mpr hz)
  choose c hc using fun i => full_value C.fire ((s+z) / C.t i)
  have hn i : c i ≠ 0 := C.v.pos_iff.mp ((hc i).symm ▸ Real.exp_pos _)
  have a : p.Lit q (fun i => (c i)⁻¹ • M i) := by
    refine ⟨_,fuel_mild p.rad q.rad hk,h.mono ?_⟩
    rintro i ⟨E,hE,kE⟩
    exact ⟨_,(hE.normalize (Real.exp_pos _) (hc i)).low (C.t_pos _),kE.smul _⟩
  exact (a.arrow C).smul (.of_forall fun i => ⟨_,(hc i).le,by simp [hn]⟩)

end Scroll

namespace TensorArrays

omit [Hot] in
lemma Tablet.literal_of_sol {A : Type} [Fintype A] [DecidableEq A] {p q : Tablet A}
    (hc : p.clay = q.clay) (h : HEq p.Sol q.Sol)
    {f : ValuationType} {L : ℝ} (hl : 1 ≤ L) : p.Literal q 1 f L := by
  classical
  cases p; cases q; dsimp at hc; cases hc
  exact ⟨_, Clay.tinted_one _ hl, fun _ _ e => by
    rw [one_mulVec, one_mulVec, ← eq_of_heq h]
    exact e⟩

namespace Tray

variable {p p' : ∀ i, Tablet (X i)} {q : ∀ i, Tablet (Y i)}
  (t : Tray C.mood d X p) (t' : Tray C.mood d X p') (u : Tray C.mood d Y q)
  {M : Mats Y X} {s : ℝ}

private lemma colored {a b} (ha : FitsInk C.mood (fun i => (p i).clay) a)
    (hb : FitsInk C.mood (fun i => (q i).clay) b)
    (h : ∀ r, s < r → ∀ᶠ i in C.U, (p i).Colored (q i) (M i) C.fire (Real.exp (r / C.t i))) :
    ((t.pack ha).lat C).Arrow (shift ((u.pack hb).lat C) s) M :=
  Scroll.arrow_speckle C _ _ fun r hr => ⟨_, (u.clay.number.mul t.clay.number).of_le
    (fun _ => Nat.mul_le_mul (le_max_right ..) (le_max_right ..)),
    (h r hr).mono fun _ hi => hi.realize ..⟩

theorem arrow_colored
    (h : ∀ r, s < r → ∀ᶠ i in C.U, (p i).Colored (q i) (M i) C.fire (Real.exp (r / C.t i))) :
    (t.lat C).Arrow (shift (u.lat C) s) M :=
  colored C t u t.clay.std u.clay.std h

theorem arrow_literal
    (h : ∀ r, s < r → ∀ᶠ i in C.U, (p i).Literal (q i) (M i) C.fire (Real.exp (r / C.t i))) :
    (t.lat C).Arrow (shift (u.lat C) s) M :=
  arrow_colored C t u fun r hr => (h r hr).mono fun _ hi => hi.colored (Real.exp_pos _).le

theorem le_literal
    (h : ∀ r > 0, ∀ᶠ i in C.U, (p i).Literal (p' i) 1 C.fire (Real.exp (r / C.t i))) :
    t.lat C ≤ t'.lat C := by
  simpa using (AmbientLattice.arrow_one_iff ..).mp (arrow_literal C t t' (M := 1) h)

theorem lat_eq_of_sol
    (h : ∀ᶠ i in C.U, (p i).clay = (p' i).clay ∧ HEq (p i).Sol (p' i).Sol) :
    t.lat C = t'.lat C := by
  apply le_antisymm
  · exact le_literal C t t' fun _ hr => h.mono fun i hi =>
      Tablet.literal_of_sol hi.1 hi.2 (Real.one_le_exp_iff.mpr (div_pos hr (C.t_pos i)).le)
  · exact le_literal C t' t fun _ hr => h.mono fun i hi =>
      Tablet.literal_of_sol hi.1.symm hi.2.symm (Real.one_le_exp_iff.mpr (div_pos hr (C.t_pos i)).le)

theorem lat_congr (h : ∀ᶠ i in C.U, p i = p' i) : t.lat C = t'.lat C :=
  lat_eq_of_sol C t t' (h.mono fun _ e => by rw [e]; exact ⟨rfl, .rfl⟩)

theorem lat_pack {a} (ha : FitsInk C.mood (fun i => (p i).clay) a) :
    (t.pack ha).lat C = t.lat C := by
  have f {a b} (ha : FitsInk C.mood (fun i => (p i).clay) a)
      (hb : FitsInk C.mood (fun i => (p i).clay) b) :
      (t.pack ha).lat C ≤ (t.pack hb).lat C := by
    rw [← shift_zero ((t.pack hb).lat C), ← AmbientLattice.arrow_one_iff]
    refine colored C t t ha hb (fun _ hr => .of_forall fun i => ?_)
    exact (Tablet.literal_of_sol rfl .rfl (Real.one_le_exp_iff.mpr
      (div_pos hr (C.t_pos i)).le)).colored (Real.exp_pos _).le
  exact le_antisymm (f ha t.clay.std) (f t.clay.std ha)

end Tray
end TensorArrays

lemma Scroll.vol_lat (p : Scroll C.mood d X) :
    vol (p.lat C) = OAI.Analysis.trim C.U (fun i => (C.wheel i).tally (p.pp i) / d i) := by
  cases C using PriceSystem.split
  · exact Rep.vol_lat (p.arch ..)
  · exact ValuedPresentation.vol_lat (p.frost ..)

lemma TensorArrays.Tray.vol_lat {p} (t : TensorArrays.Tray C.mood d X p)
    {a} (ha : TensorArrays.FitsInk C.mood (fun i => (p i).clay) a) :
    vol (t.lat C) = OAI.Analysis.trim C.U (fun i => (C.wheel i).tally ((p i).pack (a i)) / d i) := by
  rw [← t.lat_pack C ha]
  exact Scroll.vol_lat ..

end OAI.NumberTheory.Transcendence.PeriodBounds
