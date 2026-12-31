module

public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.MeterTensor
public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.Meter.Read
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Labels in separate positions

We show labels in separate positions commute, and record key coherence laws
for cylinders in triple products.

* `Meter.pair` the joint label of two labels on separate positions.
* `Meter.const_replica` if labels on separate positions agree, they are constant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open MeasureTheory Set

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem WireSys.mass_pos_iff : 0 < S.mass X ↔ Nontrivial (S.pred X) := by
  rw [← S.rk_bot (X := X), mass]
  exact ⟨fun h ↦ ⟨⊥, ⊤, ne_of_apply_ne rk h.ne⟩, fun _ ↦ rk_strictMono bot_lt_top⟩

namespace Meter

variable (m : S.Label X A) (n : S.Label Y B)

theorem measure_univ_label : m.measure univ = ENNReal.ofReal (S.mass X) := by
  rw [measure_univ, S.rk_bot, sub_zero]
  rfl

theorem law_prob (h : 0 < S.mass X) : IsProbabilityMeasure m.law := by
  have := WireSys.mass_pos_iff.mp h
  infer_instance

@[simp] theorem iso_law (e : IsoA X Y) : (m.iso e).law = m.law :=
  m.law_push (by simp)

theorem cyl_law (h : 0 < S.mass Y) : (m.cyl Y).law = m.law :=
  m.law_push h

theorem lcyl_law (h : 0 < S.mass X) : (n.lcyl X).law = n.law :=
  n.law_push h

/-- Joint label on two separate positions (assuming jointness). -/
abbrev pair : S.Label (X ⊗ₒ Y) (A × B) :=
  (m.cyl Y).prod (n.lcyl X)

section Independent
variable [S.Independent]

theorem splits_cyl (x : S.pred X) : (n.lcyl X).Splits (S.ten.cyl Y x) :=
  n.splits_left (S.pair X Y) x

theorem splits_lcyl (y : S.pred Y) : (m.cyl Y).Splits (S.ten.lcyl X y) :=
  m.splits_right (S.pair X Y) y

theorem commute_cyl_lcyl : (m.cyl Y).Commute (n.lcyl X) :=
  m.commute_onLeft_onRight n (S.pair X Y)

end Independent


section Coherence

theorem iso_braid_cyl (Y : C) :
    (m.cyl Y).iso (tBraid X Y) = m.lcyl Y :=
  Meter.ext fun _ _ ↦ rfl

theorem iso_braid_lcyl (X : C) :
    (n.lcyl X).iso (tBraid X Y) = n.cyl X :=
  Meter.ext fun _ _ ↦ S.ten.braid_lcyl X _

theorem iso_lcyl (X : C) (e : IsoA Y Z) :
    (n.lcyl X).iso ((IsoA.refl X).tensor e) = (n.iso e).lcyl X :=
  Meter.ext fun _ _ ↦ (S.ten.lcyl_map X e.hom _).symm

theorem iso_cyl_refl (e : IsoA Y Z) :
    (m.cyl Y).iso ((IsoA.refl X).tensor e) = m.cyl Z :=
  Meter.ext fun _ _ ↦ S.ten.cyl_iso e _

variable (p : S.Label (X ⊗ₒ Y) A)

theorem cyl12_eq (Z : C) : p.cyl12 Z = (p.cyl Z).iso (tAssoc ..) :=
  Meter.ext fun _ _ ↦ rfl

theorem cyl13_eq (Z : C) :
    p.cyl13 Z = (p.cyl12 Z).iso ((IsoA.refl X).tensor (tBraid ..)) :=
  Meter.ext fun _ _ ↦ rfl

theorem cyl12_cyl (Y Z : C) : (m.cyl Y).cyl12 Z = m.cyl (Y ⊗ₒ Z) :=
  Meter.ext fun _ _ ↦ S.ten.cyl_assoc _ Y Z

theorem cyl12_lcyl (X Z : C) : (n.lcyl X).cyl12 Z = (n.cyl Z).lcyl X :=
  Meter.ext fun _ _ ↦ (S.ten.lcyl_cyl_eq X Z _).symm


theorem cyl13_cyl (Y Z : C) : (m.cyl Z).cyl13 Y = m.cyl (Y ⊗ₒ Z) := by
  rw [cyl13_eq, cyl12_cyl, iso_cyl_refl]

variable (r : S.Label Z B)

theorem cyl13_lcyl (X Y : C) : (r.lcyl X).cyl13 Y = (r.lcyl Y).lcyl X := by
  rw [cyl13_eq, cyl12_lcyl, iso_lcyl, iso_braid_cyl]

theorem iso_assoc_lcyl (X Y : C) :
    (r.lcyl (X ⊗ₒ Y)).iso (tAssoc ..) = (r.lcyl Y).lcyl X :=
  Meter.ext fun _ _ ↦ S.ten.assoc_lcyl X Y _

variable [S.Independent]

theorem commute_cyl12_lcyl :
    (p.cyl12 Z).Commute ((r.lcyl Y).lcyl X) := by
  rw [cyl12_eq, ← iso_assoc_lcyl]
  exact (p.commute_cyl_lcyl r).push _

theorem commute_cyl13_lcyl :
    (p.cyl13 Z).Commute ((r.cyl Y).lcyl X) := by
  rw [cyl13_eq, ← iso_braid_lcyl, ← iso_lcyl]
  exact (p.commute_cyl12_lcyl r).push _

end Coherence

section Pair

variable [S.Independent]
variable {m n} (h : (m.cyl Y).Joint (n.lcyl X))

omit [S.Independent] in
include h in
theorem cell_pair_of_joint {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (m.pair n).cell (s ×ˢ t) = S.ten.rect (m.cell s) (n.cell t) :=
  h.cell_prod hs ht

include h

theorem measure_pair_of_joint :
    (m.pair n).measure = m.measure.prod n.measure :=
  measure_tensor (P := S.pair X Y) h

theorem law_pair_of_joint :
    (m.pair n).law = m.law.prod n.law :=
  law_tensor (P := S.pair X Y) h

omit h

theorem const_replica [MeasurableEq A] (hX : 0 < S.mass X) (hY : 0 < S.mass Y)
    {l : S.Label Y A} (he : m.cyl Y = l.lcyl X) :
    ∃ a : A, m = const _ a ∧ l = const _ a := by
  have := WireSys.mass_pos_iff.mp hX
  have hj : (m.cyl Y).Joint (l.lcyl X) := he ▸ (m.cyl Y).joint_self
  have hae : ∀ᵐ x ∂(m.pair l).measure, x.1 = x.2 := (hj.left.eq_iff hj.right).mp he
  rw [measure_pair_of_joint hj] at hae
  obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod hae).exists
  have hl := (l.read_const a).eq l.read_self ha
  refine ⟨a, push_injective (f := S.rankCyl Y) hY ?_, hl.symm⟩
  beta_reduce
  rw [push_const]
  change m.cyl Y = _
  rw [he, ← hl]
  exact push_const ..

end Pair

end Meter
end OAI.NumberTheory.Langlands
