module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Attain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Dab
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tone
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mist

/-!
# Widened selectors
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

open Analysis.Langlands

variable (s : Corona L) {F G : Score L}


def gig (u : Pulse) (p : Spot L) (f : Frame L) (n) :=
  chord (tone p.2 (wide u n)) f

variable {u : Pulse} {p : Spot L} {f : Frame L}

lemma gig_fine (hu : Smooth u) (h : p.1.facet f = f) (n) :
    Fine (gig u p f n) :=
  .chord (.single h) ((hu.wide n).tone _)

lemma gig_apply (n x) :
    gig u p f n x = wide u n x.1.toAdd * (phase p.2 x.1.toAdd * f x.2) := by
  rw [gig,chord_apply,tone_apply]; ring

lemma gig_sample (h : p.1.facet f = f) (n) (q : Spot L) :
    sample (gig u p f n) q = if q.1 = p.1 then
      angFT (wide u n) (q.2-p.2) • f else 0 := by
  rw [sample_eq,gig,mark_chord,tone_ft]
  split
  · rename_i e; rw [e,h]
  · rename_i e; rw [←h, q.1.facet_ne e, smul_zero]

lemma gig_quiet (hu : Smooth u) (hm : (∫ x, u x) = 1) (h : p.1.facet f = f) :
    s.Quiet (fun n => sample (gig u p f n)) (pip p f) := by
  obtain ⟨b,hb,hb'⟩ := wide_dom hu
  have hb0 t := (norm_nonneg _).trans (hb' 0 t)
  let a (q : Spot L) := if q.1=p.1 then ‖f‖ * b (q.2-p.2) else 0
  have ha n q : ‖sample (gig u p f n) q‖ ≤ a q := by
    rw [gig_sample h]
    unfold a
    split
    · rw [norm_smul,mul_comm ‖f‖]
      exact mul_le_mul_of_nonneg_right (hb' ..) (norm_nonneg _)
    · simp
  refine ⟨⟨?_,?_⟩,⟨_,?_,fun n q => mul_le_mul_of_nonneg_left (ha n q) (s.m_pos _)⟩⟩
  · intro q _
    simp_rw [gig_sample h]
    by_cases e : q.1 = p.1
    · simp only [pip,Prod.ext_iff,e,true_and,ite_true]
      have t := (wide_tends hm (q.2-p.2)).smul_const f
      by_cases k : q.2=p.2 <;> simpa only [sub_eq_zero,k,ite_true,ite_false,one_smul,zero_smul] using t
    · simp [pip,e,Prod.ext_iff]; exact tendsto_const_nhds
  · obtain ⟨c,hc,hc'⟩ := hb.bdd
    refine ⟨_,mul_nonneg (norm_nonneg f) hc, fun n q => (ha n q).trans ?_⟩
    unfold a
    split
    · exact mul_le_mul_of_nonneg_left (hc' _) (norm_nonneg _)
    · positivity
  · refine s.summable_quick (T := {p.1}) (fun _ => (norm_nonneg _).trans (ha 0 _)) ?_ ?_
    · intro q hq; simp only [Finset.mem_singleton] at hq; simp [a,hq]
    · intro i
      by_cases e : i=p.1
      · simpa [a,e] using (hb.translate hb0 p.2).mul (norm_nonneg f)
      · simpa [a,e] using Quick.zero

lemma scalar_zero : s.m (.scalar,0) = 0 := by
  have h : s.M .scalar {0} = 0 := measure_mono_null
    (singleton_subset_iff.mpr (show (0:ℝ) ∈ (s.M .scalar).supportᶜ from s.scalar.gap))
    (ae_iff.mp Measure.support_mem_ae)
  simp [m,cmass,measureReal_def,h]

lemma gig_white (hu : Smooth u) (hm : (∫ x, u x) = 1)
    (h : Mode.scalar.facet f = f) :
    s.Quiet (fun n => sample (gig u (.scalar,0) f n)) 0 := by
  let k := s.gig_quiet (p := (.scalar,0)) hu hm h
  refine ⟨⟨fun q hq => ?_,k.bound⟩,k.dom⟩
  have ne : q ≠ (.scalar,0) := by rintro rfl; exact hq s.scalar_zero
  simpa [pip,ne] using k.tends q hq

lemma duo {z : ℂ} {c : ℝ} (h : ‖z‖ ≤ c) :
    0 ≤ z + conj z + ((2*c : ℝ) : ℂ) := by
  rw [Complex.nonneg_iff]
  simp only [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  constructor <;> linarith [neg_le_abs z.re,Complex.abs_re_le_norm z]

lemma attain_dab (h : p.1.facet f = f) : s.Attain (dab p f) := by
  obtain ⟨u,hu,hu0,hm,-⟩ := soothe univ_mem
  obtain ⟨c,hc⟩ := f.signal.bdd
  let g := ((2*c : ℝ) : ℂ) • (Mode.scalar (L := L)).e
  have hg : Mode.scalar.facet g = g := by simp [g]
  refine ⟨fun n => gig u p f n + gig u (mate p) (star f) n + gig u (.scalar,0) g n,
    ?_, ?_, fun n => ((gig_fine hu h n).add (gig_fine hu (mate_facet h) n)).add
      (gig_fine (p := (.scalar,0)) hu hg n)⟩
  · simpa only [map_add,add_zero,dab] using
      ((s.gig_quiet hu hm h).add (s.gig_quiet hu hm (mate_facet h))).add
        (s.gig_white hu hm hg)
  · intro n x
    have hgx : g x.2 = ((2*c : ℝ) : ℂ) := mul_one _
    simp only [coe_add,Pi.add_apply,gig_apply,mate,Reading.coe_star,Pi.star_apply,
      RCLike.star_def,phase_neg,←map_mul,phase_zero,one_mul,hgx]
    rw [←mul_add,←mul_add]
    apply mul_nonneg (hu0.wide n _)
    exact duo (by rw [norm_mul,phase_norm,one_mul]; exact hc _)

public theorem attain {Y} (h : RealGrid Y) : s.Attain Y := by
  rw [← h.decompose]
  exact .sum (fun p _ => s.attain_dab (by rw [map_smul,h.facet]))

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
