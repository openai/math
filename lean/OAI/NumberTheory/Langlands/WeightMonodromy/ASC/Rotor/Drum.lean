module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Wire
public import OAI.NumberTheory.Langlands.ScorePiece
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-! One spool width and band in an emitter construction. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

/-- A proper width and slot wire, bundled with the short frequency band. -/
structure Drum (R : Arith) (K : GField) extends EpochWire R K.G where
  w : ℝ
  pos : 0 < w
  I : FBand (1/10)
  slots : Price.IsSlots bundle 1 w slot

variable {R : Arith} {K : GField}

/-- The reel associated to a family of slot wires. -/
abbrev spool (q : ℝ → EpochWire R K.G) : Reel R K.G :=
  fun b => ⟨(q b.a).bundle, fun g x => (q b.a).slot (.colored b.lo b.hi {g} x)⟩

namespace Drum

variable (d : Drum R K)

/-- The corresponding bay at our plate. -/
abbrev bay : Bay R K.G :=
  ⟨d.bundle, fun g x => d.slot (stamp d.I g x)⟩

abbrev b : Plate := ⟨d.I.lo, d.I.hi, d.w⟩

theorem ok : d.b.OK where
  age := d.pos
  lt := d.I.lt
  short := by
    change d.I.hi ≤ _
    exact sub_le_iff_le_add'.mp d.I.short

/-- Construct from a plate. Then the bay is `spool q b`. -/
def of (q : ℝ → EpochWire R K.G)
    (hq : ∀ {w}, 0 < w → Price.IsSlots (q w).bundle 1 w (q w).slot)
    (b : Plate) (ok : b.OK) : Drum R K :=
  ⟨q b.a, b.a, ok.age, ⟨b.lo, b.hi, ok.lt, sub_le_iff_le_add'.mpr ok.short⟩, hq ok.age⟩

def slab : Profile K.G := .colored d.I.lo d.I.hi Set.univ d.w

theorem len : d.I.len < 1 := d.I.len_le.trans_lt (by norm_num)

theorem coat_eq : coat d.I (fun _ : K.G => d.w) = d.slab := by
  simpa [slab] using coat_indicator d.I (Set.univ : Set K.G) d.w

private theorem eval (v : ℝ) :
    v / Nat.card K.G * ∑ _ : K.G, max d.w 0 = v * d.w := by
  simp only [max_eq_left d.pos.le, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast (Nat.card_pos (α := K.G)).ne')]

theorem slab_mass : d.slab.mass < d.w := by
  rw [← d.coat_eq, coat_mass, eval]
  exact mul_lt_of_lt_one_left d.pos d.len

theorem slab_moment : d.slab.moment = d.I.moment * d.w := by
  rw [← d.coat_eq, coat_moment, eval]

theorem fits : (coat d.I (fun _ : K.G => d.w)).mass ≤ d.w := by
  rw [d.coat_eq]
  exact d.slab_mass.le

theorem stamp_fits (g : K.G) : (stamp d.I g d.w).mass ≤ d.w := by
  rw [stamp_mass, max_eq_left d.pos.le]
  apply mul_le_of_le_one_left d.pos.le
  rw [div_le_one (by exact_mod_cast Nat.card_pos (α := K.G))]
  exact d.len.le.trans (by exact_mod_cast Nat.card_pos (α := K.G))

theorem stamps_fit : ∑ g : K.G, (stamp d.I g d.w).mass ≤ d.w := by
  simp_rw [stamp_mass, ← Finset.mul_sum, ← coat_mass]
  exact d.fits

theorem upper : d.I.upper ≤ 2 * d.I.lower := by
  rw [← div_le_iff₀ d.I.lower_pos, FBand.upper, FBand.lower, ← Real.exp_sub]
  rw [← inv_inv (Real.exp _), ← Real.exp_neg]
  have h := Real.add_one_le_exp (-(d.I.hi - d.I.lo))
  rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [d.I.short]

theorem moment : d.I.moment ≤ d.I.lower := by
  unfold FBand.moment
  linarith [d.upper]

theorem zone_eq [R.Coherent] : (⨆ g : K.G, d.bay.slot g d.w) = d.slot d.slab := by
  rw [← d.coat_eq, slot_coat d.slots d.fits]

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
