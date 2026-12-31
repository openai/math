module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Bench.ThinLayers


/-!
# Images and preimages for jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Bench

variable [Ambient R] (h : Bench l m)
include h
variable {A C : R.Bundle} {X : A.Cut} {Y Z : C.Cut}
variable {p q : Nat.Primes} {u v w k : ℝ} {a b f : Profile G}
variable {port' : Port L}

local notation "D" => port.D l
local notation "J" => jet l m port
local notation "B" => baseImage l m port
local notation "V" => approx l m port
local notation "Γ" => KernelSource.sections (jetSource l) m
local notation "r" => t.mult * Profile.mass (b - a)
local notation "H" => layer l m port
local notation "K" => grCyl l port

variable {i : Mor A.gen C.gen}
local notation "s" => (port.S t w)
local notation "I" => i ▷ₐ (Bundle.gen (port.S t w))

omit h [Ambient R] in
theorem pull_D (C : R.Bundle) (i : Mor A.gen C.gen) (f : Profile G) :
    (i ▷ₐ (port.S t w).gen).pull (D w f C) = i.ker.boxPlus (port.F l w f) := by
  simpa [Sb.boxPlus, Port.D] using Sb.boxPlus_pullL i ⊥ (port.F l w f)

omit h [Ambient R] in
theorem push_D (i : Mor A.gen C.gen) (f : Profile G) :
    (i ▷ₐ (port.S t w).gen).push (D w f A) ≤ D w f C := by
  rw [Mor.push_le_iff, pull_D]
  exact le_sup_right

theorem push_sec (hw : 0 ≤ w) (hx : m.Core A X) (hc : C.Neutral) (hi : A.Integral C i) :
    (i ▷ₐ (t.T w).gen).push (Γ w A X) ≤ Γ w C (i.push X) := by
  have hc' := h.act.core_push hx hc hi
  apply Mor.push_le_iff.mpr
  exact (h.sec.sections_mono hw hx (h.act.core_pull hc' hx.neutral hi)
    (Mor.push_le_iff.mp le_rfl)).trans_eq (h.sec.sections_pull hw hc' hx.neutral hi)

theorem push_base (hw : 0 ≤ w) (hx : m.Core A X) (hc : C.Neutral) (hi : A.Integral C i) :
    (I).push (B w f A X) ≤ B w f C (i.push X) := by
  rw [baseImage, baseImage, Mor.push_sup]
  refine sup_le_sup ?_ (push_D ..)
  rw [← Mor.seq_push, wl_seq_wr, ← wr_seq_wl, Mor.seq_push]
  exact Mor.push_mono _ (h.push_sec hw hx hc hi)

open scoped RankMetric

theorem push_jet_le (hf : port.Fits w f) (hx : m.Core A X)
    (hc : C.Neutral) (hi : A.Integral C i) :
    (I).push (J w f A X) ≤ J w f C (i.push X) := by
  obtain ⟨Z,hz,ht,hz'⟩ := h.seq hx
  obtain ⟨p,hp⟩ := h.usa
  refine le_of_tendsto_of_tendsto (((I).continuous_push.tendsto _).comp (hz' hf))
    (h.tendsto hf (h.act.core_push hx hc hi) ((i.continuous_push.tendsto _).comp ht)
      fun n => h.act.core_push (hz n).1 hc hi)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨u,hu,hu',he⟩ := ((eventually_ge_atTop w).and
    ((eventually_ge_atTop 0).and (h.eventually_eq hf hp (hz n)))).exists
  refine le_trans ?_ (h.approx_le hf (h.act.core_push (hz n).1 hc hi) hp hu hu')
  dsimp only [Function.comp_apply]
  rw [he, approx, approx, Mor.push_le_iff, ← Mor.seq_pull, wr_seq_wl, ← wl_seq_wr i, Mor.seq_pull]
  exact Mor.pull_mono _ (Mor.push_le_iff.mp (h.push_base hu' (hz n).1 hc hi))

theorem push_layer_le (hb : port.Fits w b) (hx : m.Core A X)
    (hc : C.Neutral) (hi : A.Integral C i) :
    (I).push (H w a b A X) ≤ H w a b C (i.push X) :=
  le_inf (((I).push_mono inf_le_left).trans (h.push_jet_le hb hx hc hi))
    (((I).push_mono inf_le_right).trans (push_D ..))

theorem clear_kernel (ha : A.Neutral) (hc : C.Neutral) (hi : A.Integral C i) :
    A.Clear i.ker := by
  rw [← Mor.pull_bot]
  refine h.act.clear_of_fixed (h.act.core_pull (h.act.core_bot hc) ha hi) fun z => ?_
  rw [h.act.act_pull (h.act.core_bot hc) ha hi, h.act.act_bot hc]

variable [T2Space G]

theorem push_layer (hab : a ≤ b) (hb : port.Fits w b) (hx : m.Core A X)
    (hc : C.Neutral) (hi : A.Integral C i) :
    H w a b C (i.push X) = (I).push (H w a b A X) ⊔ D w b C := by
  have hc' := h.act.core_push hx hc hi
  refine (eq_of_le_of_rk_ge (sup_le (h.push_layer_le hb hx hc hi) (h.D_layer hab hb hc')) ?_).symm
  rw [h.rank_layer hab hb hc', ← le_sub_iff_add_le', ← gap_eq, Mor.gap_gc]
  have hk := h.clear_kernel hx.neutral hc hi
  have he : (I).pull (D w b C) ⊓ D w a A = H w a b A i.ker := by
    rw [pull_D, h.clear hab hb hx.neutral hk]
    exact (Sb.grCol_eq _ (h.pkt.anti hb.valid hab)).symm
  have hr : gap X i.ker = rk (i.push X) := by
    rw [← i.pull_bot, ← Mor.gap_gc, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
  have hle : H w a b A X ≤ D w a A := inf_le_right
  rw [← hr, ← h.gap_layer hab hb hx (h.act.core_clear hx.neutral hk), ← he,
    gap, inf_comm ((I).pull _), ← inf_assoc, inf_eq_left.mpr hle, gap]

theorem gap_push (hab : a ≤ b) (hb : port.Fits w b) (hx : m.Core A X) (hy : m.Core C Y)
    (hi : A.Integral C i) :
    gap ((I).push (H w a b A X)) (H w a b C Y) = r * gap (i.push X) Y := by
  rw [← h.gap_layer hab hb (h.act.core_push hx hy.neutral hi) hy,
    h.push_layer hab hb hx hy.neutral hi, gap_eq, gap_eq,
    sup_assoc, sup_eq_right.mpr (h.D_layer hab hb hy)]

omit [T2Space G] in
theorem top_layer (hab : a ≤ b) (hb : port.Fits w b) (hc : C.Neutral) :
    H w a b C ⊤ = D w a C := by
  have ht := h.act.clear_of_fixed (h.act.core_top hc) (h.act.act_top hc)
  rw [h.clear hab hb hc ht, grCyl, Sb.grCol, AF.sub_top, grCut, top_inf_eq,
    sup_eq_left.mpr (h.D_anti hb.valid hab C)]

theorem pull_layer (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y)
    (ha : A.Neutral) (hi : A.Integral C i) :
    H w a b A (i.pull Y) = (I).pull (H w a b C Y) ⊓ D w a A := by
  have ha' := h.act.core_pull hy ha hi
  have hg (Z) (hz : m.Core A Z) :
      gap (H w a b A Z) ((I).pull (H w a b C Y)) = gap (H w a b A Z) (H w a b A (i.pull Y)) := by
    rw [← Mor.gap_gc, h.gap_push hab hb hz hy hi, h.gap_layer hab hb hz ha', Mor.gap_gc]
  have hle : H w a b A (i.pull Y) ≤ D w a A := inf_le_right
  refine eq_of_le_of_rk_ge (le_inf (gap_eq_zero.mp ?_) hle) ?_
  · rw [hg _ ha', gap_self]
  · have hh := hg _ (h.act.core_top ha)
    rw [h.top_layer hab hb ha, gap, gap, inf_eq_right.mpr hle,
      sub_right_inj, inf_comm] at hh
    exact hh.le

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
