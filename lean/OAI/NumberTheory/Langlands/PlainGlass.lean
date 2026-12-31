module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Metric
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Collar
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Orthogonal
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.EmSees

/-!
# Ordinary window lattices

Given distance, rank and fresh order, recover all glass
properties by right-angle distance identities (and rank).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


private lemma cross (hf : Frame f) {q} (hq : Reg q) :
    Integrable (fun x => (f x - q x.1)^2 - (q x.1)^2) rays := by
  obtain ⟨b,-,h⟩ := ae_le_of_memLp_top hq
  have m := hq.aemeasurable.comp_quasiMeasurePreserving qm_fst
  have i : Integrable (fun x => q x.1 * f x) rays := by
    refine (hf.integrable.const_mul b).mono' (m.mul hf.meas).aestronglyMeasurable ?_
    filter_upwards [qm_fst.ae h,hf.nonneg] with x hx fx
    rw [norm_mul,Real.norm_of_nonneg fx,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx fx
  refine (hf.integrable_sq.sub (i.const_mul 2)).congr (.of_forall fun _ => ?_)
  simp only [Pi.sub_apply]
  ring

variable [PictureAPI] [EmMetricTheorem]
variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r
variable {A : Sample p n}

private lemma collar_tap (hf : Fit A f) {q} (hq : IsTap q)
    (hn : ∀ᵐ a ∂ω, 0 ≤ q a) :
    window C A (collar f q) =
      window C A f ⊓ (makeBank C).shade (labOf A) q := by
  have hg := hf.collar hq.reg hn
  obtain ⟨_,hi,hb⟩ := hf.narrow
  apply eq_inf_of_right_angle (mono C r hg hf collar_le)
    (le_shade C r hg hq hn (.of_forall fun _ => min_le_right ..))
  erw [metric C r hf hg hi hb (hb.weaken hg.nonneg collar_le), dist_comm,
    dist_shade C r hg hq, dist_shade C r hf hq, add_left_comm,
    ← integral_add (hf.integrable_sub_sq hg.toFrame) (cross hg.toFrame hq.reg)]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [collar]
  rcases min_choice (f x) (q x.1) with h|h <;> rw [h] <;> ring

private lemma sup_eq (hf : Fit A f) (hg : Fit A g) (hs : Fit A (f ⊔ g)) :
    window C A (f ⊔ g) = window C A f ⊔ window C A g := by
  obtain ⟨I,hi,hb⟩ := hs.narrow
  have h : f ≤ᵐ[rays] f ⊔ g := .of_forall fun _ => le_sup_left
  have k : g ≤ᵐ[rays] f ⊔ g := .of_forall fun _ => le_sup_right
  have h' := hb.weaken hf.nonneg h
  have k' := hb.weaken hg.nonneg k
  apply eq_sup_of_right_angle (mono C r hf hs h) (mono C r hg hs k)
  rw [metric C r hf hs hi h' hb, metric C r hg hs hi k' hb, metric C r hf hg hi h' k',
    ← integral_add (hf.integrable_sub_sq hs.toFrame) (hg.integrable_sub_sq hs.toFrame)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.sup_apply]
  rcases max_choice (f x) (g x) with e|e <;> rw [e] <;> ring
private lemma inf_eq (hf : Fit A f) (hg : Fit A g) (hs : Fit A (f ⊔ g)) :
    window C A (f ⊓ g) = window C A f ⊓ window C A g := by
  have hm := hf.inf hg.toFrame
  have le := le_inf (mono C r hm hf (.of_forall fun _ => inf_le_left))
    (mono C r hm hg (.of_forall fun _ => inf_le_right))
  by_contra h
  have v := add_lt_add_right (rk_strictMono (lt_of_le_of_ne le h))
    (rk (window C A f ⊔ window C A g))
  rw [rk_sup_add_rk_inf,← sup_eq C r hf hg hs] at v
  apply v.ne
  simp only [Em.rk_eq,rank C r hf,rank C r hg,rank C r hs,rank C r hm]
  rw [← integral_add hs.integrable hm.integrable,← integral_add hf.integrable hg.integrable]
  exact integral_congr_ae (.of_forall fun _ => max_add_min _ _)
private lemma peel_eq (hf : Fit A f) {t} (ht : 0 ≤ t) :
    window C A f ⊔ Em.c G _ t = (window C A (peel t f)).translate t := by
  obtain ⟨_,hi,hb⟩ := hf.narrow
  have hp := hf.peel ht
  have h := mono_warm C r hf hp hi hb (hb.weaken hp.nonneg (hf.peel_le ht)) ht
    (.of_forall fun _ => sub_le_iff_le_add.mp (le_max_left ..))
  have k := (Em.translate_le_translate t).mpr (nonneg C r hp)
  rw [Em.translate_c,zero_add] at k
  have e : window C A (collar f (fun _ => t)) = window C A f ⊓ Em.c G _ t :=
    (collar_tap C r hf (.const t) (.of_forall fun _ => ht)).trans
      (congrArg _ ((makeBank C).shade_const _ t))
  by_contra ne
  have v := add_lt_add_left (rk_strictMono (lt_of_le_of_ne (sup_le h k) ne))
    (rk (window C A f ⊓ Em.c G _ t))
  rw [rk_sup_add_rk_inf, Em.rk_c, ← e] at v
  have hc := hf.collar (reg_const t) (.of_forall fun _ => ht)
  apply v.ne
  simp only [Em.rk_eq,Em.state_translate,lon_warm,rank C r hf,rank C r hp,rank C r hc]
  rw [add_right_comm _ (t * _),← integral_add hp.integrable hc.integrable]
  refine congrArg (· + _) (integral_congr_ae (.of_forall fun x => ?_))
  change f x = max (f x - t) 0 + min (f x) t
  grind

public lemma glass (A : Sample p n) : Glass (makeBank C) 1 (Fit A) (window C A) where
  nonneg := nonneg C r
  zero := zero C r A
  mono := mono C r
  shade := by
    intro f q hf hq hn z
    have h := collar_all (makeBank C) (window C A) 1
      (fun hf hq hn => collar_tap C r hf hq hn)
      (fun hf hg hn hi hj => by rw [one_mul]; exact metric C r hf hg hn hi hj) hf hq hn
    change z ≤ window C A (collar f q) ↔ _
    exact (iff_of_eq (congrArg (z ≤ ·) h)).trans le_inf_iff
  inf hf hg hs z := (iff_of_eq (congrArg (z ≤ ·) (inf_eq C r hf hg hs))).trans le_inf_iff
  sup hf hg hs z := (iff_of_eq (congrArg (· ≤ z) (sup_eq C r hf hg hs))).trans sup_le_iff
  lon_eq hf := by rw [Nat.cast_one,one_mul]; exact rank C r hf
  dist_sq hf hg hs := by
    obtain ⟨_,hi,hb⟩ := hs.narrow
    rw [Nat.cast_one,one_mul]
    exact metric C r hf hg hi
      (hb.weaken hf.nonneg (.of_forall fun _ => le_sup_left))
      (hb.weaken hg.nonneg (.of_forall fun _ => le_sup_right))
  peel_iff := by
    intro f t hf ht X x v
    have warmup (y : Em G (labOf A)) : Sees (y.translate t) (warm x t) v ↔ Sees y x v :=
      emit_warm_iff _
    change Sees (G := G) _ x v ↔ Sees (Em.c G _ 0) x v ∧ _
    rw [← warmup,← peel_eq C r hf ht,sees_sup_iff, and_comm,
      ← warmup (Em.c ..),Em.translate_c,zero_add]
    rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

