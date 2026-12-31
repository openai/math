module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Prism
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Scores
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
import OAI.NumberTheory.Langlands.Bose.Squeeze

/-!
# Capacity of the seam wedge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Filter Topology

private lemma prism_mass {f : ℝ × ℂ → ℝ} {t : ℝ} (hf : Integrable f (volume.prod slice))
    (hf0 : ∀ x, 0 ≤ f x) (ht : 0 < t) :
    t * (∫ z, f (squeeze t z) ∂liquid3) ≤ ∫ z, f z ∂(volume.prod slice) := by
  rw [← slice_liquidDensity] at hf ⊢
  have e := liquidDensity.integral_squeeze ht.ne' hf
  rw [abs_of_pos ht,smul_eq_mul,bulk_liquidDensity] at e
  rw [e]
  rw [← liquidDensity.scaled_zero] at hf ⊢
  exact integral_mono_measure (liquidDensity.scaled_le _) (ae_of_all _ hf0) hf

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {P}

namespace Rig

variable (g : Rig P)
variable {s : Spot} {b : ℝ}

def ratio := g.σ / g.scale

lemma ratio_pos : 0 < g.ratio := div_pos g.gap g.scale_pos

private lemma sqz (z) : (g.u z, z.snd) = squeeze g.ratio z := by
  ext
  · change g.σ * z.fst / g.scale = (g.σ / g.scale) * z.fst
    ring
  all_goals rfl

private lemma deficit_eq :
    g.deficit = fun z => g.scale * (flag J ∘ squeeze g.ratio) z := by
  ext z; rw [deficit,sqz]; rfl

lemma deficit_integrable : Integrable g.deficit liquid3 := by
  rw [g.deficit_eq]
  exact (integrable_squeeze g.ratio_pos.ne' (flag_total J).1).const_mul _

def shortfall :=
  g.scale^2 / g.σ * ((1+2*J.ε)^2 * (area * J.area))

lemma deficit_beta [BetaAPI] (hb : 0 < b) :
    Integrable g.deficit (beta b) ∧ (∫ z, g.deficit z ∂(beta b)) ≤ g.shortfall := by
  refine ⟨g.deficit_integrable.mono_measure (BetaAPI.le_liquid3 hb),
    (integral_mono_measure (BetaAPI.le_liquid3 hb) (ae_of_all _ g.deficit_nonneg)
      g.deficit_integrable).trans ?_⟩
  rw [shortfall,← (flag_total J).2,g.deficit_eq,integral_const_mul]
  have mass := prism_mass (flag_total J).1
    (indicator_nonneg (f := fun z : ℝ × ℂ => |z.1|) fun _ _ => abs_nonneg _) g.ratio_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (div_nonneg (sq_nonneg _) g.gap.le))
  rw [← mul_assoc,show g.scale^2 / g.σ * g.ratio = g.scale by
    have := g.scale_pos; have := g.gap; rw [ratio]; field_simp]
  exact le_rfl


private lemma share_eq (s l) :
    g.share s l = P.hit s l ∘ squeeze g.ratio := by ext; rw [share,sqz]; rfl

lemma share_integrable (hs : J.Leaf s) (l) : Integrable (g.share s l) liquid3 := by
  rw [g.share_eq]
  exact integrable_squeeze g.ratio_pos.ne' (P.hit_total hs l).1

def Full (s : Spot) (b : ℝ) : Prop :=
  ∀ l, g.target b l ≤ s.q * (b * ∫ z, g.share s l z ∂(beta b))


variable [BetaAPI]

lemma often_full {ι : Type*} {G : ι → Rig P} {F : Filter ι}
    (hG : Tendsto (fun i => (G i).ratio) F atTop) (hs : J.Leaf s) :
    ∀ᶠ i in F, ∀ᶠ b in atTop, (G i).Full s b := by
  simp only [Full, eventually_all]
  intro l
  rcases (P.quota_nonneg l).eq_or_lt with he | he
  · refine .of_forall fun i => ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [target,← he,mul_zero,zero_div, mul_zero]
    exact mul_nonneg hs.toFit.pos.le
      (mul_nonneg hb (integral_nonneg (fun _ => P.hit_nonneg hs.toFit l _)))
  have hd : (1-J.ε)^3 * P.quota l <
      s.q * l.1.val * (∫ z, P.hit s l z ∂(volume.prod slice)) :=
    (mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (by linarith [J.tiny])
      (by linarith [J.εpos]) (by decide)) he).trans_le (P.hit_mass hs l)
  have hm := (tendsto_squeeze (P.hit_total hs l).1 (t := fun i => (G i).ratio)
    (by simpa only [abs_of_pos (ratio_pos _)] using hG)).const_mul (s.q * l.1.val)
  filter_upwards [hm.eventually (lt_mem_nhds hd)] with i hi

  have hi' : (1-J.ε)^3 * P.quota l <
      s.q * l.1.val * ((G i).ratio * ∫ z, (G i).share s l z ∂liquid3) := by
    rw [share_eq]
    rw [abs_of_pos (G i).ratio_pos] at hi
    exact hi
  have hu := (((BetaAPI.tendsto ((G i).share_integrable hs l)).const_mul _).const_mul _).eventually
    (lt_mem_nhds hi')
  filter_upwards [eventually_ge_atTop (0:ℝ),hu] with b hb hy
  rw [target]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_of_lt hy) (P.pos _).le)
    (mul_nonneg hb (div_nonneg (G i).scale_pos.le (G i).gap.le)))
  apply le_of_eq
  have := (G i).gap; have := (G i).scale_pos; have := P.pos l.1
  rw [ratio]
  field_simp

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
