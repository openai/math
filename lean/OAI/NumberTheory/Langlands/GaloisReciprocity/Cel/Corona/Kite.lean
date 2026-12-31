module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Wash

/-!
# Isolating the fixed term in amplification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable {s : Corona L} {b : s.Feed} {F G : Score L}


inductive Kite (b : s.Feed) : (ℝ → Score L) → Prop
  | strand {X} (d : ℝ) (hd : |d| ∈ Icc (1:ℝ) 2) (h : Wet b X) :
      Kite b (fun t => shift (d*t) X)
  | add {f g} (hf : Kite b f) (hg : Kite b g) :
      Kite b (fun t => f t + g t)

variable {f g : ℝ → Score L}

lemma Kite.wet (h : Kite b f) (t) : Wet b (f t) := by
  induction h with
  | strand _ _ h => exact h.slide _
  | add _ _ i j => exact i.add j

private structure Separate (s : Corona L) (f g : ℝ → Score L) : Prop where
  apart : ∀ᶠ t in fog, Apart (f t) (g t)
  melt : Tendsto (fun t => s.residue (f t) (g t)) fog (𝓝 0)

private lemma Separate.symm (h : Separate s f g) : Separate s g f :=
  ⟨h.apart.mono fun _ h => h.symm, h.melt.congr fun _ => s.residue_symm ..⟩

private lemma Separate.weave {v} (hf : Separate s v f) (hg : Separate s v g)
    (h : ∀ t, Fine (f t)) (k : ∀ t, Fine (g t)) :
    Separate s v (fun t => f t + g t) := by
  refine ⟨(hf.apart.and hg.apart).mono fun _ i => i.1.add_right i.2, ?_⟩
  simp_rw [s.residue_add _ (h _) (k _)]
  simpa using hf.melt.add hg.melt

private lemma separation (hf : Kite b f) (hg : Kite b g) :
    Separate s f (fun t => g (3*t)) := by
  induction hf with
  | add h k i j =>
    exact (i.symm.weave j.symm (fun _ => (h.wet _).fine) (fun _ => (k.wet _).fine)).symm
  | @strand F d hd _ =>
    induction hg with
    | add h k i j =>
      exact i.weave j (fun _ => (h.wet _).fine) (fun _ => (k.wet _).fine)
    | @strand G e he h =>
      have hn : e*3-d ≠ 0 := by
        apply sub_ne_zero.mpr
        intro hk
        have hh := hd.2
        rw [←hk,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hh
        linarith [he.1]
      have eqn t : shift (d*t) (shift ((e*3-d)*t) G) = shift (e*(3*t)) G := by
        rw [shift_shift,show d*t+(e*3-d)*t=e*(3*t) by ring]
      constructor
      · filter_upwards [spacing_apart F G hn] with t ht
        simpa only [eqn] using ht.shift (d*t)
      · exact (s.spacing_residue F h.fine hn).congr
          fun _ => by beta_reduce; rw [←eqn,s.residue_shift]

lemma isolate (hf : Kite b f) {W} (hw : Wet b W) {c}
    (h : ∀ d : ℝ, d ≠ 0 → Ceiling (fun t => s.defect (W + f (d*t))) c) :
    s.defect W ≤ 2*c := by
  have hp := separation hf hf
  have h1 : Ceiling (fun t => s.defect (W + f t)) c := by simpa using h _ one_ne_zero
  have h2 := (h1.add (h 3 (by norm_num))).add (Ceiling.of_tendsto hp.melt)
  rw [add_zero,← two_mul] at h2
  apply h2.le
  filter_upwards [hp.apart] with t ht
  exact (le_add_of_nonneg_left (((hw.add (hf.wet _)).add (hf.wet _)).nonneg)).trans
    (hw.mix (hf.wet _) (hf.wet _) ht)

lemma Kite.first (h : Wet b F) : Kite b (fun t => shift t F) := by
  simpa using Kite.strand 1 (by norm_num) h

lemma Kite.neg (h : Wet b F) : Kite b (fun t => shift (-t) F) := by
  simpa using Kite.strand (-1) (by norm_num) h

private def tail (F G U V : Score L) (t : ℝ) :=
  shift t (F*V) + shift t (U*G) + shift (2*t) (U*V)

private lemma tail_eq (F G U V : Score L) (t) :
    F*G + tail F G U V t = (F + shift t U) * (G + shift t V) := by
  rw [tail,add_mul,mul_add,mul_add,mul_shift,shift_mul,shift_mul,mul_shift,shift_shift,two_mul]
  abel

private lemma two_eps (hf : Wet b F) (hg : Wet b G) {ε} (hε : 0 < ε) :
    s.defect (F*G) ≤ 2*((s.defect F + ε)*(s.defect G + ε)) := by
  obtain ⟨U,hu,i⟩ := hf.cancel_fee hε
  obtain ⟨V,hv,j⟩ := hg.cancel_fee hε
  have k : Kite b (tail F G U V) :=
    ((Kite.first (hf.mul hv)).add (Kite.first (hu.mul hg))).add
      (.strand 2 (by norm_num) (hu.mul hv))
  apply isolate k (hf.mul hg)
  intro d hd
  simp_rw [tail_eq]
  refine ((i d hd).mul (j d hd) (fun _ => s.fee_pos _) (fun _ => s.fee_pos _)).mono' ?_
  intro t
  have h := hf.add (hu.slide (d*t))
  have l := hg.add (hv.slide (d*t))
  exact (s.defect_fee _).trans (s.fee_mul h.sunny l.sunny h.fin l.fin)

lemma Wet.two (hf : Wet b F) (hg : Wet b G) :
    s.defect (F*G) ≤ 2*(s.defect F * s.defect G) := by
  have hc : Continuous (fun ε => 2*((s.defect F + ε)*(s.defect G + ε))) := by fun_prop
  simpa using ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    (mem_of_superset self_mem_nhdsWithin fun _ h => two_eps hf hg h)

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
