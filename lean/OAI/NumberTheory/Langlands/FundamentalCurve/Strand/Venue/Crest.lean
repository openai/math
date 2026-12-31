module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Wash

/-! Fray convergence, depth profiles, isometry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter _root_.Topology

variable [SlopeTensor B.R]
    {f g : ℕ → Gauge L.H} {p q : L.Pt → ℝ}

lemma Budgeted.rep (P : D.Budgeted) (hp : InCone (eta L) p)
    (h : Tendsto (fun n => D.fray (f n) p) atTop (𝓝 0)) : D.Represents f p := by
  refine ⟨?_,hp,squeeze_zero (fun _ => rollGap_nonneg ..) (fun n => P.fray_depth _ hp) h⟩
  refine squeeze_zero (fun _ => Gauge.delta_nonneg ..)
    (fun _ => P.delta_fray _ _ hp) ?_
  simpa only [Function.comp_apply,add_zero] using (h.comp Gauge.fst_limit).add (h.comp Gauge.snd_limit)

namespace Solid

variable (P : D.Solid)
include P

lemma frays (h : D.Represents f p) :
    Tendsto (fun n => D.fray (f n) p) atTop (𝓝 0) := by
  have c := h.2.1
  have k : Tendsto (fun n => rollGap (eta L) (D.depth (f n)) p) atTop (𝓝 0) := h.2.2
  have d : Tendsto (fun n => (f n).delta (f n)) atTop (𝓝 0) := h.1.self
  refine squeeze_zero (fun _ => P.fray_nonneg _ c) ?_ ((add_zero (0:ℝ)) ▸ d.add k)
  intro n
  exact (P.fray_lip _ c (P.depth_cone _)).trans
    (add_le_add (P.fray_delta _ _) (rollGap_comm ..).le)

lemma mass_limit (h : D.Represents f p) :
    Tendsto (fun n => (f n).mass) atTop (𝓝 (∫ x, p x ∂eta L)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => P.fray_mass _ h.2.1) (P.frays h)

lemma profile (h : Gauge.Effective f) : ∃ p, D.Represents f p := by
  obtain ⟨p,hp,hf⟩ := rollGap_complete (fun n => P.depth_cone (f n))
    (squeeze_zero (fun _ => rollGap_nonneg ..) (fun _ => P.depth_delta ..) h)
  exact ⟨p,h,hp,hf⟩

lemma plus (h : D.Represents f p) (k : D.Represents g q) :
    D.Represents (fun n => (f n).product (g n)) (p + q) := by
  have c := h.2.1.add k.2.1
  refine P.rep c (squeeze_zero (fun _ => P.fray_nonneg _ c)
    (fun _ => P.fray_product _ _ h.2.1 k.2.1) ?_)
  simpa only [add_zero] using (P.frays h).add (P.frays k)

lemma isometry (h : D.Represents f p) (k : D.Represents g q) :
    Tendsto (fun n => (f n).delta (g n)) atTop (𝓝 (rollGap (eta L) p q)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun _ => P.approx_delta _ _ h.2.1 k.2.1) ?_
  simpa only [add_zero] using (P.frays h).add (P.frays k)

lemma equivalent (h : D.Represents f p) (k : D.Represents g q) :
    Gauge.Equivalent f g ↔ p =ᵐ[eta L] q := by
  rw [← rollGap_zero h.2.1 k.2.1]
  unfold Gauge.Equivalent
  have i := P.isometry h k
  exact ⟨tendsto_nhds_unique i, fun e => e ▸ i⟩

lemma exactly (h : D.Represents f p) (k : Gauge.Effective g) (hq : InCone (eta L) q)
    (e : Gauge.Equivalent f g) (a : p =ᵐ[eta L] q) : D.Represents g q := by
  obtain ⟨p',h'⟩ := P.profile k
  have he := ((P.equivalent h h').mp e).symm.trans a
  refine ⟨k,hq,h'.2.2.congr (fun n => ?_)⟩
  exact integral_congr_ae (he.mono (fun x hx => by simp [hx]))

end Solid

lemma fray_zero (D : Venue L) (f : Gauge L.H) : D.fray f 0 = f.mass := by
  simp [fray,stitch,D.thread_zero]

lemma fray_nil (D : Venue L) : D.fray (.ofIdeal 1) 0 = 0 := by
  rw [fray_zero,Gauge.ideal_mass,Ideal.mass_one]

lemma Budgeted.zero (P : D.Budgeted) : D.Represents (fun _ => .ofIdeal 1) 0 := by
  refine P.rep .zero ?_
  simp [fray_nil]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
