module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
public import OAI.NumberTheory.Langlands.Length.EGap
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Lattice for the positive part

Use finite-length subobjects even in a category of huge objects. The
positive lowering action is specified by actual endomorphisms of the huge
carrier, tagged on this type (one window may be read at several scales).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped ENNReal Ac

variable {C : Ac} [Abel C]

/-- Action by a semigroup of central scalars, as far as this one object is
concerned. -/
structure Shutter (X : C) where
  op : ℝ → Mor X X
  push_le (t : ℝ) (S : Sb X) : (op t).push S ≤ S
  nonpos {t : ℝ} : t ≤ 0 → op t = aid X
  add {s t : ℝ} : 0 ≤ s → 0 ≤ t → op (s + t) = op t ≫ₐ op s

variable [EMeasured C] {X Y : C}

/-- The finite-length part of a window. -/
@[ext]
structure Snapshot (a : Shutter X) where
  val : Sb X
  lt : (elen C).sb val < ⊤

namespace Snapshot

variable {a : Shutter X}

instance : PartialOrder (Snapshot a) := PartialOrder.lift val fun _ _ => Snapshot.ext

lemma val_le {x y : Snapshot a} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

lemma val_injective : Function.Injective (@val _ _ _ _ a) := fun _ _ => Snapshot.ext

instance : Lattice (Snapshot a) where
  sup x y := ⟨x.val ⊔ y.val, ((elen C).sb_sup_le ..).trans_lt (ENNReal.add_lt_top.mpr ⟨x.lt, y.lt⟩)⟩
  le_sup_left _ _ := val_le.mp le_sup_left
  le_sup_right _ _ := val_le.mp le_sup_right
  sup_le _ _ _ h k := val_le.mp (sup_le (val_le.mpr h) (val_le.mpr k))
  inf x y := ⟨x.val ⊓ y.val, ((elen C).sb_mono inf_le_left).trans_lt x.lt⟩
  inf_le_left _ _ := val_le.mp inf_le_left
  inf_le_right _ _ := val_le.mp inf_le_right
  le_inf _ _ _ h k := val_le.mp (le_inf (val_le.mpr h) (val_le.mpr k))

instance : OrderBot (Snapshot a) where
  bot := ⟨⊥, by simp⟩
  bot_le _ := val_le.mp bot_le

@[simp]
lemma val_sup (x y : Snapshot a) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp]
lemma val_inf (x y : Snapshot a) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp]
lemma val_bot : (⊥ : Snapshot a).val = ⊥ := rfl

instance : Ranked (Snapshot a) where
  rk x := ((elen C).sb x.val).toReal
  rk_strictMono x y h := by
    rw [ENNReal.toReal_lt_toReal x.lt.ne y.lt.ne, ← Length.eGap_add_sb _ y.val x.val,
      inf_eq_right.mpr (val_le.mpr h.le)]
    rw [add_comm]
    exact ENNReal.lt_add_right x.lt.ne (fun he =>
      h.not_ge (val_le.mp ((elen_faithful C).eGap_eq_zero.mp he)))
  rk_sup_add_rk_inf x y := by
    rw [← ENNReal.toReal_add (x ⊔ y).lt.ne (x ⊓ y).lt.ne,
      ← ENNReal.toReal_add x.lt.ne y.lt.ne, val_sup, val_inf, Length.modular]

lemma rk_eq (x : Snapshot a) : rk x = ((elen C).sb x.val).toReal := rfl

@[simp]
lemma rk_bot : rk (⊥ : Snapshot a) = 0 := by simp [rk_eq]

lemma ofReal_rk (x : Snapshot a) : ENNReal.ofReal (rk x) = (elen C).sb x.val :=
  ENNReal.ofReal_toReal x.lt.ne

lemma eGap_lt (x y : Snapshot a) : (elen C).eGap x.val y.val < ⊤ := by
  simpa using ((elen C).eGap_anti_right _ (bot_le (a := y.val))).trans_lt (by simpa using x.lt)

lemma gap_val (x y : Snapshot a) : gap x y = ((elen C).eGap x.val y.val).toReal := by
  rw [gap, sub_eq_iff_eq_add, rk_eq, rk_eq, ← ENNReal.toReal_add (x.eGap_lt y).ne (x ⊓ y).lt.ne,
    val_inf, Length.eGap_add_sb]

lemma ofReal_gap (x y : Snapshot a) : ENNReal.ofReal (gap x y) = (elen C).eGap x.val y.val := by
  rw [gap_val, ENNReal.ofReal_toReal (x.eGap_lt y).ne]

instance : MetricSpace (Snapshot a) := Ranked.metricSpace _

lemma edist_eq (x y : Snapshot a) : edist x y = (elen C).sbEDist x.val y.val := by
  rw [edist_dist]
  change ENNReal.ofReal (gap x y + gap y x) = _
  rw [ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..), ofReal_gap, ofReal_gap]
  rfl

instance [ELengthComplete C] : CompleteSpace (Snapshot a) := by
  apply EMetric.complete_of_cauchySeq_tendsto
  simp only [EMetric.cauchySeq_iff, EMetric.tendsto_atTop, edist_eq]
  intro u hu
  obtain ⟨x, hx⟩ := ELengthComplete.complete X (fun n => (u n).val) hu
  refine ⟨⟨x, ?_⟩, hx⟩
  obtain ⟨n, hn⟩ := hx ⊤ ENNReal.zero_lt_top
  refine ((elen C).sb_le_eGap_add _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, (u n).lt⟩)
  specialize hn n le_rfl
  rw [Length.sbEDist_comm] at hn
  exact ((elen C).eGap_le_sbEDist ..).trans_lt hn

instance [ELengthComplete C] : RankCC (Snapshot a) := RankMetric.rankCC_of_completeSpace _

/-- Push across objects, no compatibility between shutters required here. -/
def push (b : Shutter Y) (f : Mor X Y) (x : Snapshot a) : Snapshot b :=
  ⟨f.push x.val, ((elen C).sb_push_le ..).trans_lt x.lt⟩

@[simp]
lemma val_push (b : Shutter Y) (f : Mor X Y) (x : Snapshot a) :
    (push b f x).val = f.push x.val := rfl

lemma gap_push_le (b : Shutter Y) (f : Mor X Y) (x y : Snapshot a) :
    gap (push b f x) (push b f y) ≤ gap x y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (gap_nonneg ..), ofReal_gap, ofReal_gap]
  exact (elen C).eGap_push ..

instance : Lowers (Snapshot a) where
  lower t x := push a (a.op t) x
  lower_le _ _ := val_le.mp (a.push_le ..)
  lower_sup _ _ _ := Snapshot.ext (Mor.push_sup ..)
  lower_nonpos hs _ := Snapshot.ext (by rw [a.nonpos hs, val_push, Mor.aid_push])
  lower_add hs ht _ := Snapshot.ext (by rw [a.add hs ht, val_push, Mor.seq_push]; rfl)
  gap_lower_le _ _ _ := gap_push_le ..

@[simp]
lemma val_lower (t : ℝ) (x : Snapshot a) : (lower t x).val = (a.op t).push x.val := rfl

/-- Kernel part. -/
def film (x : Snapshot a) (t : ℝ) : Snapshot a :=
  ⟨x.val ⊓ (a.op t).ker, ((elen C).sb_mono inf_le_left).trans_lt x.lt⟩

@[simp]
lemma val_film (x : Snapshot a) (t : ℝ) : (x.film t).val = x.val ⊓ (a.op t).ker := rfl

lemma le_film {x y : Snapshot a} {t : ℝ} :
    y ≤ x.film t ↔ y ≤ x ∧ lower t y = ⊥ := by
  rw [← val_le, val_film, le_inf_iff, val_le, ← Mor.pull_bot, ← Mor.push_le_iff, ← val_lower,
    ← val_bot (a := a), val_le, le_bot_iff]

lemma rk_film (x : Snapshot a) (t : ℝ) : rk (x.film t) = clip x ⊥ t := by
  rw [clip, gap_eq, gap_eq, sup_bot_eq, sup_bot_eq, sub_sub_sub_cancel_right,
      eq_sub_iff_add_eq, add_comm, rk_eq, rk_eq, rk_eq,
      ← ENNReal.toReal_add (lower t x).lt.ne (x.film t).lt.ne, val_film, val_lower,
      Length.sb_push_add]

end Snapshot

end OAI.NumberTheory.Langlands.LatticeModifications

