module

import OAI.NumberTheory.Langlands.VelocityChip
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.RayDefs
public import OAI.NumberTheory.Langlands.CIntegralMeter

/-!
# Integral meters from midpoint lines

If a score and its opposite advance from a form so that the form
is always the midpoint, their meter is integral there.
-/

noncomputable section

open OAI.Geometry.Langlands

namespace OAI.NumberTheory.Langlands.BT
variable {D : Type*} [Lattice D] [Ranked D] [BT D] [Flat D] [MetricSpace D] [BTMetric D]

private theorem midpoint_clip {x y z : D} (h : interp y z (1/2) = x) (a t : ℝ) :
    shift x t ≤ (shift y (-a) ⊓ shift x t) ⊔ (shift z (a + 2*t) ⊓ shift x t) := by
  let w := ((0 : Ramp).mix .id (1/2)).add t
  have : w ≤ ((0 : Ramp).add (-a) ⊓ w) ⊔ (Ramp.id.add (a + 2*t) ⊓ w) := by
    intro s
    simp only [w, Ramp.sup_apply, Ramp.inf_apply, Ramp.add_apply,
      Ramp.mix_apply _ _ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      Ramp.zero_apply, Ramp.id_apply, le_max_iff, le_min_iff, le_refl, and_true]
    exact or_iff_not_imp_left.mpr fun hs => by linarith
  simpa only [apt_sup, apt_inf, w, apt_add, apt_zero, apt_id, ← interp_eq_apt, h] using
    monotone_apt y z this

end OAI.NumberTheory.Langlands.BT

universe u

namespace OAI.NumberTheory.Langlands
open scoped Ac
open EBT Set _root_.Filter

variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C]
variable [TauDepth C] [Measured C] [LengthComplete C] {P : FG C}

namespace CForm

private theorem chip_upper (x : CForm P) (F : Score2 (Sb P)) {s t : ℝ} (ht : 0 ≤ t) {U}
    (h : F.gt s ≤ U) :
    eshift (advance x F) (-s) ⊓ eshift x t ≤ chip x U t := by
  rw [← advance_ind _ _ ht]
  rcases ht.eq_or_lt with e|ht
  · subst t
    have e : (Score2.ind U).scale 0 = 0 := Score2.toScore_injective (by simp)
    rw [e, advance_zero, eshift_zero]
    exact inf_le_right
  rw [le_advance]
  intro r
  rcases le_or_gt t r with htr|hrt
  · exact mono_project _ (inf_le_right.trans (eshift_mono le_rfl htr))
  refine le_trans (mono_project _ inf_le_left) ?_
  rw [project_eshift, project_eshift, ← eshift_le_eshift _ _ s,
    eshift_add, neg_add_cancel, eshift_zero, eshift_add]
  apply project_advance
  rw [Sb.ker_proj, Score2.toScore_scale, Score2.toScore_ind, Score.gt_scale _ ht, Score.gt_ind]
  split
  · exact le_top
  · rename_i hn
    rw [ite_eq_left (by rwa [div_lt_one ht])]
    exact (F.gt_antitone (by rw [div_lt_iff₀ ht] at hn; linarith)).trans h

end CForm

open CForm Topology

variable {L X : LForm P} {x : L.Cell} {F G : Score2 (Sb P)}

private theorem chip_mid
    (h : ∀ n : ℝ, 0 < n →
      interp ((L.velocity F).ray x n) ((L.velocity G).ray x n) (1/2) = x)
    (s t : ℝ) (ht : 0 ≤ t) :
    eshift x.val t ≤ chip x.val (F.gt s) t ⊔ chip x.val (G.ge (-s)) t := by
  let := Ranked.metricSpace (Sb P)
  refine ge_of_tendsto (tendsto_const_nhds.sup_nhds
    (tendsto_chip _ ht (G.toScore.tendsto_gt_left (-s)))) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < -s)
  obtain ⟨n, hn, hnr⟩ : ∃ n : ℝ, 0 < n ∧ n * s + 2*t ≤ -(n * r) := by
    have h₁ : 0 < -s-r := by linarith
    refine ⟨(2*t+1)/(-s-r), by positivity, ?_⟩
    linarith [div_mul_cancel₀ (2*t+1) h₁.ne']
  have h₀ := Cell.val_le.mpr (BT.midpoint_clip (h n hn) (n*s) t)
  simp only [Cell.val_sup, Cell.val_inf, Cell.val_shift, L.velocity_ray_val] at h₀
  refine h₀.trans (sup_le_sup (chip_upper _ _ ht ?_) ?_)
  · rw [Score2.toScore_scale, Score.gt_scale _ hn, mul_div_cancel_left₀ _ hn.ne']
  · refine le_trans (inf_le_inf (eshift_mono le_rfl hnr) le_rfl) (chip_upper _ _ ht ?_)
    rw [Score2.toScore_scale, Score.gt_scale _ hn, mul_div_cancel_left₀ _ hn.ne']

/-- Line through a form implies integrality. Stated as a midpoint test. -/
public theorem LForm.integralMeter_of_midpoint {m : Meter (Sb P) ℝ}
    (hx : x.val = Finish.mk X)
    (hf : F.toScore = m.score) (hg : G.toScore = m.negScore)
    (h : ∀ n : ℝ, 0 < n →
      interp ((L.velocity F).ray x n) ((L.velocity G).ray x n) (1/2) = x) :
    X.IntegralMeter m := by
  apply integralMeter_of_generateFrom (borel_eq_generateFrom_Ioi ℝ).symm
  rintro _ ⟨s, rfl⟩
  rw [proj_iff_chip m measurableSet_Ioi, ← hx, compl_Ioi]
  intro t ht
  have hc := chip_mid h s t ht
  rwa [hf, hg, Meter.gt_score, Meter.ge_negScore, neg_neg] at hc

end OAI.NumberTheory.Langlands

/-! ## A meter marking a given line -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac
open EBT Set _root_.Filter

variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C]
variable [TauDepth C] [Measured C] [LengthComplete C] {P : FG C}

namespace Meter

variable {L X Y : LForm P}

/-- A meter describing the velocity of a line at both ends. -/
structure Marks (m : Meter (Sb P) ℝ) (f : ℝ → L.Cell) : Prop where
  line : IsGeoLine f
  pos : (L.velocity.symm (titsEnd f)).toScore = m.score
  neg : (L.velocity.symm (titsBack f)).toScore = m.negScore

namespace Marks

variable {m : Meter (Sb P) ℝ} {f : ℝ → L.Cell} {x : L.Cell}

theorem unique {m' : Meter (Sb P) ℝ} (h : m.Marks f) (h' : m'.Marks f) : m = m' :=
  ext_score (h.pos.symm.trans h'.pos) (h.neg.symm.trans h'.neg)

theorem integralMeter (h : m.Marks f) (hx : GeoParallel f x) (hx' : x.val = Finish.mk X) :
    X.IntegralMeter m := by
  have := BT.cat L.Cell
  apply LForm.integralMeter_of_midpoint hx' h.pos h.neg
  intro t ht
  rw [IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply,
    ← slide_nonneg _ _ ht.le, ← slide_neg _ _ ht.le,
    h.line.interp_slide hx hx _ _ (by norm_num) (by norm_num),
    show (1 - 1/2)*t + 1/2 * -t = 0 by ring, slide_zero, interp_self]

private theorem ray_val (v : Tits L.Cell) (x : L.Cell) (t : ℝ) :
    (v.ray x t).val = CForm.advance x.val ((L.velocity.symm v).scale t) :=
  by simpa using L.velocity_ray_val x (L.velocity.symm v) t

private theorem ray_one (v : Tits L.Cell) (x : L.Cell) :
    (v.ray x 1).val = CForm.advance x.val (L.velocity.symm v) :=
  by simpa using L.velocity_ray_one_val x (L.velocity.symm v)

theorem parallel (h : m.Marks f) (hx : CForm.IntegralMeter x.val m) :
    GeoParallel f x := by
  have := BT.cat L.Cell
  apply (h.line.parallel_iff zero_lt_one).mpr
  apply Cell.ext
  rw [slide_neg _ _ zero_le_one, slide_nonneg _ _ zero_le_one, ray_one, ray_one]
  exact hx.cancel h.pos h.neg

theorem parallel_iff (h : m.Marks f) (hx : x.val = Finish.mk X) :
    GeoParallel f x ↔ X.IntegralMeter m :=
  ⟨fun h' => h.integralMeter h' hx,
    fun h' => h.parallel (by rwa [hx, CForm.integralMeter_mk])⟩

/-- Movement by a scalar reading. -/
theorem slide_advance (h : m.Marks f) (t : ℝ) {n : Meter (Sb P) ℝ}
    (r : m.Read n (t * ·)) :
    ∃ F : Score2 (Sb P), F.toScore = n.score ∧
      ∀ x : L.Cell, (slide f x t).val = CForm.advance x.val F := by
  rcases le_total 0 t with ht|hn
  · simp_rw [slide_nonneg _ _ ht, ray_val]
    refine ⟨_, ?_, fun _ => rfl⟩
    rw [Score2.toScore_scale, h.pos]
    exact (m.read_self.realizes.scale ht).eq_of r.realizes (fun _ => rfl)
  · obtain ⟨t, ht, rfl⟩ : ∃ s, 0 ≤ s ∧ t = -s := ⟨-t, by simpa, by simp⟩
    simp_rw [slide_neg _ _ ht, ray_val]
    refine ⟨_, ?_, fun _ => rfl⟩
    rw [Score2.toScore_scale, h.neg]
    apply (m.read_self.realizes_neg.scale ht).eq_of r.realizes
    intro x
    erw [neg_mul, mul_neg]
    rfl

variable {t s : ℝ} {a : Set ℝ}

/-- Plateau to a point of higher velocity. -/
theorem to_slide (h : m.Marks f) (hx : GeoParallel f x)
    (hX : x.val = Finish.mk X) (hY : (slide f x t).val = Finish.mk Y)
    (ha : MeasurableSet a) (hb : ∀ᵐ r ∂m.measure, r ∈ a → s ≤ t * r) :
    (X.shift s).Integral Y (m.proj a) := by
  have r := m.read_map (t * ·) (by fun_prop)
  obtain ⟨F, hf, hy⟩ := h.slide_advance t r
  rw [hy, hX] at hY
  have hx' := CForm.integralMeter_mk.mpr (h.integralMeter hx hX)
  have hc : m.cell a ≤ F.ge s := by
    rw [hf, ge_score, r.cell_eq measurableSet_Ici, cell_le_iff _ ha (by measurability)]
    exact hb
  have := hx'.to_advance hc
  rwa [Finish.eshift_mk, hY, CForm.integral_mk] at this

/-- Plateau from a point of lower velocity. -/
theorem from_slide (h : m.Marks f) (hx : GeoParallel f x)
    (hX : x.val = Finish.mk X) (hY : (slide f x t).val = Finish.mk Y)
    (ha : MeasurableSet a) (hb : ∀ᵐ r ∂m.measure, r ∈ a → t * r ≤ s) :
    Y.Integral (X.shift s) (m.proj a) := by
  have r := m.read_map (t * ·) (by fun_prop)
  obtain ⟨F, hf, hy⟩ := h.slide_advance t r
  rw [hy, hX] at hY
  have hx' := CForm.integralMeter_mk.mpr (h.integralMeter hx hX)
  have hc : F.gt s ≤ m.cell aᶜ := by
    rw [hf, gt_score, r.cell_eq measurableSet_Ioi,
      cell_le_iff _ (by measurability) ha.compl]
    filter_upwards [hb] with u hu hu' hu''
    exact (hu hu'').not_gt hu'
  have := hx'.from_advance ha hc
  rwa [Finish.eshift_mk, hY, CForm.integral_mk] at this

end Marks
end Meter
end OAI.NumberTheory.Langlands
