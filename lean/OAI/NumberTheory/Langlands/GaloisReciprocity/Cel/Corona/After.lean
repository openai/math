module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Flash
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Wash
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Seed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Oxide.Carton
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Budget

/-!
# The positive residual functional
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

open Analysis.Langlands

variable (s : Corona L) {F G : Score L}


variable (k : Flash L)

/-- Value of the limiting positive functional, on a domain including the required tests. -/
structure After (G : Score L) (z : ℂ) : Prop where
  fine : Fine G
  tends (c : ℂ) : Tendsto (fun n => s.residue (k.spark n) (c • G)) atTop (𝓝 ((c*z).re))

namespace After

variable {s k} {z w : ℂ}

lemma add (h : s.After k F z) (g : s.After k G w) : s.After k (F+G) (z+w) := by
  refine ⟨h.fine.add g.fine,fun c => ?_⟩
  rw [mul_add,Complex.add_re]
  exact ((h.tends c).add (g.tends c)).congr
    fun _ => by rw [smul_add,s.residue_add _ (h.fine.csmul _) (g.fine.csmul _)]

lemma smul (h : s.After k G z) (c : ℂ) : s.After k (c • G) (c*z) :=
  ⟨h.fine.csmul _,fun d => by simpa [mul_smul,mul_assoc] using h.tends (d*c)⟩

end After

lemma residue_star (hg : Fine G) :
    s.residue (star F) (star G) = s.residue F G := by
  have ep : 2*s.pair (star F) (star G) = 2*s.pair F G := by
    refine tendsto_nhds_unique (s.spacing_cross (star F) hg.star one_ne_zero)
      ((s.spacing_cross F hg one_ne_zero).congr fun r => ?_)
    rw [show shift (1*r) (star G) = star (shift (1*r) G) from rfl,s.cross_star]
    rfl
  unfold residue
  rw [s.cross_star,ep]
  rfl

lemma fine_price (hf : Fine F) (h : Sunny F) : s.price F ≠ ∞ := by
  rw [s.exact_price h,s.Q_eq hf]
  exact ENNReal.ofReal_ne_top

lemma two_colors (hf : Fine F) (hg : Fine G) (sf : Sunny F) (sg : Sunny G)
    (hd : Apart F G) : 0 ≤ s.residue F G := by
  have h := s.fee_add sf sg hd (s.fine_price hf sf) (s.fine_price hg sg)
  rw [s.exact_fee (sf.add sg) (hf.add hg), s.exact_fee sf hf,s.exact_fee sg hg,
    s.q_add hf hg] at h
  exact sub_nonneg.mpr (by linarith)

lemma After.positive {s : Corona L} {k} {z} (h : s.After k G z)
    (hp : ∀ x, 0 ≤ (G x).re) (late : ∀ x, x.1.toAdd ≤ 0 → G x = 0) : 0 ≤ z.re := by
  have su : Sunny (G + star G) := by
    intro x
    change 0 ≤ G x + conj (G x)
    constructor
    · simpa using add_nonneg (hp x) (hp x)
    · simp
  have ht := h.tends 1
  simp only [one_smul,one_mul] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have pos := s.two_colors (k.fine n) (h.fine.add h.fine.star) (k.sunny n) su (by
    intro x
    rcases le_or_gt x.1.toAdd 0 with e | e
    · simp [late x e]
    · rw [k.before n x e,zero_mul])
  rw [s.residue_add _ h.fine h.fine.star] at pos
  have eq := s.residue_star (F := k.spark n) h.fine
  rw [(k.sunny n).fixed] at eq
  linarith

lemma note_spark (h : Fine G) (i : Mode L) (μ : Measure ℝ) [μ.HasTemperateGrowth] :
    Tendsto (fun n => ∫ t, waveNote (k.spark n) G i t ∂μ) atTop
      (𝓝 (∫ t, ⟪i.e,mark (i,t) G⟫_ℂ ∂μ)) := by
  obtain ⟨g,gi,hg⟩ := ((h.quick_mark i).mul (norm_nonneg i.e)).dominator (μ := μ)
  apply tendsto_integral_of_dominated_convergence g
    (fun n => (h.note _ i μ).aestronglyMeasurable) gi
  · exact fun n => ae_of_all _ fun t =>
      (norm_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_right
        (k.bound n (i,t)) (norm_nonneg _)).trans (hg t))
  · exact ae_of_all _ fun t => (k.tends (i,t)).inner tendsto_const_nhds

def echoAt (i : Mode L) (f : ℝ → ℂ) :=
  timeKernel s.S i.offset (s.coeff i) f - (∫ t, angFT f t ∂s.M i)/(2*π)

lemma residue_single (i : Mode L) (h : Fine G) (b : Banded G {i}) (F) :
    s.residue F G = ((∫ t, waveNote F G i t ∂s.light i) -
      (∫ t, waveNote F G i t ∂s.dark i) - (∫ t, waveNote F G i t ∂s.M i)).re / (2*π) := by
  have e := s.note_cross F h i
  have eq := b.eq
  rw [Finset.sum_singleton] at eq
  rw [eq] at e
  rw [residue,e,s.pair_sum F h b,Finset.sum_singleton,listen]
  simp only [Complex.sub_re]
  ring

lemma after_chord {u : Pulse} (hu : Smooth u) (i : Mode L) :
    s.After k (chord u i.e) (i.peak * s.echoAt i u) := by
  have g := Fine.chord (Trig.e i) hu
  refine ⟨g, fun c => ?_⟩
  let G := c • chord u i.e
  have h : Fine G := g.csmul c
  have b : Banded G {i} := ((Band.single i.facet_e).chord _).smul c
  have lim (μ : Measure ℝ) [μ.HasTemperateGrowth] :
      Tendsto (fun n => ∫ t, waveNote (k.spark n) G i t ∂μ) atTop
        (𝓝 ((c * i.peak) * ∫ t, angFT u t ∂μ)) := by
    have l := note_spark k h i μ
    have eq t : ⟪i.e,mark (i,t) G⟫_ℂ = c * i.peak * angFT u t := by
      unfold G
      rw [map_smul,mark_chord,i.facet_e,inner_smul_right,
        inner_smul_right,inner_self_eq_norm_sq_to_K]
      simp
      rw [← i.norm_e_sq,Complex.ofReal_pow]
      ring
    simpa only [eq, integral_const_mul] using l
  have id := (s.signed i).represents u hu u.signal.2
  have total := ((lim (s.light i)).sub (lim (s.dark i))).sub (lim (s.M i))
  rw [← mul_sub, id] at total
  have fin := ((Complex.continuous_re.tendsto _).comp total).div_const (2*π)
  change Tendsto (fun n => s.residue (k.spark n) G) _ _
  simp_rw [s.residue_single i h b]
  simp only [Function.comp_apply] at fin
  convert fin using 2
  unfold echoAt Oxide.coeff
  rw [← Complex.div_ofReal_re]
  congr 1
  push_cast
  field_simp

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
