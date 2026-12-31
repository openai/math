module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Purse
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Two price bumps on a grade curve
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Sleeve

open scoped Ac

variable {C : Ac} [Abel C] (L : Length C ℝ)

/-- Oscillation control needed around a center z on a fee curve, with a
single chosen reserve d > 0. -/
def Quiet (d z : ℚ) (r : ℚ → ℝ) (u : ℝ) :=
  ∀ w, 0 ≤ w → z - 2*d ≤ w → w ≤ z + 2*d → |r w - r z| ≤ u

/-- Cheap room for the reserve. -/
def Room (d z w : ℚ) := 0 ≤ w ∧ w ≤ z + 2*d

variable {X : ℚ → C} (down : ∀ s t, Mor (X s) (X t))

/-- Vertical two-sided grade estimate over a narrow interval.
`r s` is strict-sector income. -/
structure Knit (d z : ℚ) (r : ℚ → ℝ) : Prop where
  pos : 0 < d
  nn : 0 ≤ z
  total : L (X 0) ≤ r 0
  seq {s t} : Room d z s → 0 ≤ t → t ≤ s → down s t ≫ₐ down t 0 = down s 0
  low {s} : Room d z s → r s ≤ L.rk (down s 0)
  high {s t} : Room d z s → 0 ≤ t → t ≤ s-d → L.rk (down s t) ≤ r (s-d)

/-- Squeezing hypothesis on horizontal credit at the bottom of
the curve. Lower bound includes a fee-zero entry; upper only
needed strictly inside. -/

structure Clasp {Y : C} (i : IsoA (X 0) Y) (d z : ℚ) (S : Sb Y) : Prop where
  in_ : (down (z+d) 0 ≫ₐ i.hom).range ≤ S
  out_ : 2*d < z → S ≤ (down (z-d) 0 ≫ₐ i.hom).range

variable {L down} {d z : ℚ} {r : ℚ → ℝ} {u : ℝ}

private lemma cost {w : ℚ} (g : Quiet d z r u) (h : 0 ≤ w)
    (l : z-2*d ≤ w) (k : w ≤ z+2*d) :
    r z - u ≤ r w ∧ r w ≤ r z + u := by
  obtain ⟨a,b⟩ := abs_le.mp (g w h l k)
  constructor <;> linarith

theorem Knit.purse (b : Knit L down d z r)
    {Y : C} {i : IsoA (X 0) Y} {S : Sb Y} (k : Clasp down i d z S) (g : Quiet d z r u) :
    Purse L S (down (z+d) 0 ≫ₐ i.hom) (down (z+2*d) (z+d)) (r z) u := by
  have p := b.pos; have n := b.nn
  have room : Room d z (z+2*d) := ⟨by linarith,le_rfl⟩
  refine ⟨k.in_,?_,?_,?_⟩
  · rw [← Mor.seq_assoc, b.seq room (by linarith) (by linarith), L.rk_seq_monic _ i.hom_monic]
    exact le_trans (cost g room.1 (by linarith) room.2).1 (b.low room)
  · exact (b.high room (by linarith) (by linarith)).trans
      (cost g (by linarith) (by linarith) (by linarith)).2
  · by_cases h : 2*d < z
    · apply (L.sb_mono (k.out_ h)).trans
      change L.rk _ ≤ _
      rw [L.rk_seq_monic _ i.hom_monic]
      exact (b.high ⟨by linarith, by linarith⟩ le_rfl (by linarith)).trans
        (cost g (by linarith) (by linarith) (by linarith)).2
    · apply (L.sb_mono le_top).trans
      rw [L.sb_top,← L.iso i]
      exact b.total.trans (cost g le_rfl (by linarith) (by linarith)).2

/-- Obtaining the high estimate by inserting an annihilated shift of
complementary rank. -/
lemma high_complement {A B D : C} {f : Mor A B} {g : Mor D A} {y : ℝ}
    (z : g ≫ₐ f = 0) (h : L A - y ≤ L.rk g) :
    L.rk f ≤ y := by
  have k : L A - y ≤ L.sb f.ker :=
    h.trans (L.sb_mono (Mor.range_le_ker_iff.mpr z))
  linarith [L.ker_add_rk f]

lemma Quiet.scale (g : Quiet d z r u) {a : ℝ} (p : 0 ≤ a) :
    Quiet d z (fun t => r t * a) (u * a) := by
  intro t n l k
  rw [← sub_mul, abs_mul, abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_right (g t n l k) p

section
variable {M : Type*} {V V' D D' : C}
    {β : M → Mor V D} {β' : M → Mor V' D'}
    {f : Mor V V'} {g : Mor D D'}

/-- Comparing the image of a fee cross-section to the horizontal
span at the target, by joint earnings compatibility. -/
lemma buckle_high
    (nat : ∀ i, β i ≫ₐ g = f ≫ₐ β' i)
    (joint : ∀ {T : C} {u v : Mor D T}, (∀ i, β i ≫ₐ u = β i ≫ₐ v) → u = v)
    {S : Sb V'} (above : f.range ≤ S) {E : Sb D'}
    (spreads : ∀ i, (β' i).push S ≤ E) : g.range ≤ E := by
  suffices g ≫ₐ E.proj = 0 by simpa using Mor.range_le_ker_iff.mpr this
  apply joint
  intro i
  rw [Mor.seq_zero, ← Mor.seq_assoc, nat, ← Mor.range_le_ker_iff,
      Mor.range_seq, Sb.ker_proj]
  exact ((β' i).push_mono above).trans (spreads i)

lemma buckle_low
    (nat : ∀ i, β i ≫ₐ g = f ≫ₐ β' i)
    {S : Sb V'} (below : S ≤ f.range) (i) :
    (β' i).push S ≤ g.range := by
  apply ((β' i).push_mono below).trans
  rw [← Mor.range_seq, ← nat, Mor.range_seq]
  exact Mor.push_le_range ..

end
