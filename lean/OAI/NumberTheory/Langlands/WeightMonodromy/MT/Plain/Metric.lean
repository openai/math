module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Seed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Distances and rank for ordinary windows
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


variable [PictureAPI]

lemma ray_distance (C : Input T G) (X : L) {q y} (hy : T.Slot q y)
    {u v} (hu : IsTap u) (hv : IsTap v)
    {I} (hn : Narrow (Real.log q) I) (hf : Mask f I) (hg : Mask g I) :
    dist (C.ray X u f y) (C.ray X v g y) ^ 2 =
      logCard X * (∫ a, (u a - v a)^2 ∂ω) + crossEnergy (u-v) (f-g) := by
  rw [Input.ray, Input.ray, C.pictureLaw.metric X hy hu hv (fun _ => ⟨_,hn,hf,hg⟩),
    Fintype.sum_unique]

lemma ray_distance_zero (C : Input T G) (X : L) {q y} (hy : T.Slot q y)
    {I} (hn : Narrow (Real.log q) I) (hf : Mask f I) (hg : Mask g I) :
    dist (C.ray X 0 f y) (C.ray X 0 g y) ^ 2 = ∫ x, (f x - g x)^2 ∂rays := by
  rw [ray_distance C X hy (show IsTap 0 from .const 0)
    (show IsTap 0 from .const 0) hn hf hg]
  simp [crossEnergy]

variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r
variable {A : Sample p n}

lemma metric (hf : Fit A f) (hg : Fit A g)
    {I} (hn : Narrow A.width I) (hi : InBand f I) (hj : InBand g I) :
    dist (window C A f) (window C A g) ^ 2 = ∫ x, (f x - g x)^2 ∂rays := by
  rw [← Em.dist_state,state C r hf,state C r hg]
  exact ray_distance_zero C _ (A.slot r) hn ⟨hf.toFrame,hi⟩ ⟨hg.toFrame,hj⟩

lemma dist_zero (hf : Fit A f) :
    dist (window C A f) 0 ^ 2 = ∫ x, (f x)^2 ∂rays := by
  obtain ⟨_,hn,hb⟩ := hf.narrow
  simpa [zero C r] using metric C r hf (fit_zero A) hn hb (inBand_zero _)

lemma dist_shade (hf : Fit A f) {q} (hq : IsTap q) :
    dist (window C A f) ((makeBank C).shade (labOf A) q) ^ 2 =
      G.rate (labOf A).lab * (∫ a, (q a)^2 ∂ω) +
        ∫ x, ((f x - q x.1)^2 - (q x.1)^2) ∂rays := by
  obtain ⟨_,hn,hb⟩ := hf.narrow
  erw [← Em.dist_state,state C r hf,shade_lens C _ hq,
    ← C.pictureLaw.zero (labOf A).lab hq (A.slot r), C.pictureLaw.rate]
  have h := ray_distance C (labOf A).lab (A.slot r) (show IsTap 0 from .const 0) hq hn
    ⟨hf.toFrame,hb⟩ (mask_zero _)
  simp only [crossEnergy,Pi.zero_apply,zero_sub,neg_sq,sub_zero,
    Pi.neg_apply,neg_add_eq_sub] at h
  exact h
set_option backward.isDefEq.respectTransparency.types false in
lemma rank (hf : Fit A f) :
    lon (window C A f).state = ∫ x, f x ∂rays := by
  have h := dist_shade C r hf (.const 1)
  have e : (∫ x, ((f x - 1)^2 - 1^2) ∂rays) =
      (∫ x, (f x)^2 ∂rays) - 2 * ∫ x, f x ∂rays := by
    rw [← integral_const_mul,
      ← integral_sub hf.integrable_sq (hf.integrable.const_mul _)]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  rw [(makeBank C).shade_const, ← Em.dist_state, Em.state_c] at h
  change dist _ (anchor G _ _) ^ 2 = _ at h
  rw [dist_anchor_sq,
    show dist (window C A f).state 0 ^ 2 = _ from dist_zero C r hf,
    integral_const,e] at h
  simp at h
  linarith
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

