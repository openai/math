module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Bleach
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Ceiling

/-!
# Single-cone amplification: setup and dilution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}


/-- Defect in the energy formula. -/
def defect (F : Score L) := s.fee F - s.q F

/-- Defect in polarization. -/
def residue (F G : Score L) := (s.cross F G).re - 2*s.pair F G

@[simp] lemma defect_zero : s.defect 0 = 0 := by simp [defect]

lemma defect_smul (hf : Sunny F) {c} (hc : 0 ≤ c) :
    s.defect (c • F) = c^2 * s.defect F := by
  rw [defect,s.fee_smul hf hc, q_smul,defect,mul_sub]

lemma defect_shift (hf : Sunny F) (t) : s.defect (shift t F) = s.defect F := by
  rw [defect,s.fee_shift hf,q_shift,defect]

lemma defect_fee (F) : s.defect F ≤ s.fee F := sub_le_self _ (s.q_pos _)

lemma residue_add (F) {H} (hg : Fine G) (hh : Fine H) :
    s.residue F (G+H) = s.residue F G + s.residue F H := by
  simp only [residue, s.cross_add, Complex.add_re, s.pair_add _ hg hh]
  ring

lemma residue_symm (F G) : s.residue F G = s.residue G F := by
  rw [residue,residue,← s.cross_swap, Complex.conj_re,pair_symm]

lemma residue_shift (F G t) : s.residue (shift t F) (shift t G) = s.residue F G := by
  rw [residue,residue,s.cross_shift,pair_shift]

lemma spacing_residue (F) (hg : Fine G) {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun r => s.residue F (shift (d*r) G)) fog (𝓝 0) := by
  simpa [residue] using (s.spacing_cross F hg hd).sub ((s.spacing_pair F hg d).const_mul 2)

lemma spacing_q (hf : Fine F) (hg : Fine G) (d : ℝ) :
    Tendsto (fun r => s.q (F + shift (d*r) G)) fog (𝓝 (s.q (F+G))) := by
  simp only [s.q_add hf (hg.shift _), s.q_add hf hg, q_shift]
  exact tendsto_const_nhds.add ((s.spacing_pair F hg d).const_mul 2)

structure Feed where
  u : Score L
  sunny : Sunny u
  ink_one : ink u = 1
  fine : Fine u
  fin : s.price u ≠ ∞

variable {s} {b : s.Feed}

def Wet (b : s.Feed) (F : Score L) : Prop :=
  ∃ X, Sunny X ∧ X * (b.u * b.u) = F

namespace Wet

lemma zero : Wet b 0 := ⟨_,.zero,zero_mul _⟩

lemma sunny (h : Wet b F) : Sunny F := by
  obtain ⟨_,h,rfl⟩ := h
  exact h.mul (b.sunny.mul b.sunny)

lemma fin (h : Wet b F) : s.price F ≠ ∞ := by
  obtain ⟨_,h,rfl⟩ := h
  exact s.price_pair h b.sunny b.fin b.sunny b.fin

lemma fine (h : Wet b F) : Fine F := by
  obtain ⟨_,_,rfl⟩ := h
  exact (b.fine.mul_left _).mul_left _

lemma add (hf : Wet b F) (hg : Wet b G) : Wet b (F+G) := by
  obtain ⟨_,h,rfl⟩ := hf
  obtain ⟨_,k,rfl⟩ := hg
  exact ⟨_,h.add k,add_mul ..⟩

lemma smul (hf : Wet b F) {c : ℝ} (hc : 0 ≤ c) : Wet b (c • F) := by
  obtain ⟨_,h,rfl⟩ := hf
  exact ⟨_,h.smul hc,smul_mul_assoc ..⟩

lemma slide (hf : Wet b F) (t) : Wet b (shift t F) := by
  obtain ⟨_,h,rfl⟩ := hf
  exact ⟨_,h.shift t,shift_mul ..⟩

lemma mul (hf : Wet b F) (hg : Wet b G) : Wet b (F*G) := by
  obtain ⟨_,h,rfl⟩ := hg
  exact ⟨_,hf.sunny.mul h,mul_assoc ..⟩

lemma mix {W} (hw : Wet b W) (hf : Wet b F) (hg : Wet b G) (h : Apart F G) :
    s.defect (W+F+G) + s.defect W ≤
      s.defect (W+F) + s.defect (W+G) + s.residue F G := by
  have hm := s.fee_mix hw.sunny hf.sunny hg.sunny h (hw.add hf).fin (hw.add hg).fin
  unfold defect residue
  rw [s.q_add (hw.add hf).fine hg.fine,s.q_add hw.fine hg.fine,pair_symm s (W+F),
    s.pair_add _ hw.fine hf.fine,pair_symm s G W,pair_symm s G F]
  linarith

lemma merge (hf : Wet b F) (hg : Wet b G) {d : ℝ} (hd : d ≠ 0) :
    Ceiling (fun r => s.defect (F+shift (d*r) G)) (s.defect F + s.defect G) := by
  have hc := (Ceiling.const (s.defect F + s.defect G)).add
    (Ceiling.of_tendsto (s.spacing_residue F hg.fine hd))
  rw [add_zero] at hc
  apply hc.mono
  filter_upwards [spacing_apart F G hd] with r hr
  simpa [s.defect_shift hg.sunny] using mix zero hf (hg.slide _) hr

lemma complement (hf : Wet b F) {ε} (hε : 0 < ε) :
    ∃ G, Wet b G ∧ s.q (F+G) < ε := by
  obtain ⟨X,hx,rfl⟩ := hf
  obtain ⟨Y,hy,h,hq⟩ := s.majorant hx hε
  refine ⟨_,⟨_,h,rfl⟩,?_⟩
  rw [←add_mul, add_sub_cancel]
  exact (s.q_contract hy _).trans_lt (by simpa [b.sunny.ink_mul b.sunny,b.ink_one])

private lemma halve (hf : Wet b F) {c ε}
    (h : ∀ G, Wet b G → s.q (F+G) < ε → c ≤ s.defect G)
    (hg : Wet b G) (hq : s.q (F+G) < ε) : 2*c ≤ s.defect G := by
  let H := (2:ℝ)⁻¹ • G
  have hp : 0 ≤ (2:ℝ)⁻¹ := by norm_num
  have hh : Wet b H := hg.smul hp
  have e : F + H + H = F + G := by rw [add_assoc]; unfold H; rw [←add_smul]; norm_num
  have htt := s.spacing_q (hf.add hh).fine hh.fine 1
  rw [e] at htt
  have hk : c ≤ s.defect H + s.defect H := by
    apply (hh.merge hh one_ne_zero).le
    filter_upwards [htt.eventually (gt_mem_nhds hq)] with r hr
    exact h _ (hh.add (hh.slide _)) (by rw [←add_assoc]; exact hr)
  unfold H at hk
  rw [s.defect_smul hg.sunny hp] at hk
  linarith

lemma cancel (hf : Wet b F) {ε} (hε : 0 < ε) :
    ∃ G, Wet b G ∧ s.q (F+G) < ε ∧ s.defect G < ε := by
  by_contra! h
  have h' (n : ℕ) : ∀ G, Wet b G → s.q (F+G) < ε → 2^n * ε ≤ s.defect G := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact fun _ => halve hf ih
  obtain ⟨G,hg,hq⟩ := hf.complement hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s.defect G / ε) (show (1:ℝ)<2 by norm_num)
  exact ((div_lt_iff₀ hε).mp hn).not_ge (h' n G hg hq)

lemma cancel_fee (hf : Wet b F) {ε} (hε : 0 < ε) :
    ∃ G, Wet b G ∧ ∀ d : ℝ, d ≠ 0 →
      Ceiling (fun r => s.fee (F + shift (d*r) G)) (s.defect F + ε) := by
  obtain ⟨G,hg,hq,hl⟩ := hf.cancel (half_pos hε)
  refine ⟨G,hg,fun d hd => ?_⟩
  have h := (hf.merge hg hd).add (Ceiling.of_tendsto (s.spacing_q hf.fine hg.fine d))
  refine (h.widen (show _ ≤ s.defect F + ε by linarith)).mono' ?_
  exact fun _ => (sub_add_cancel ..).symm.le

lemma nonneg (hf : Wet b F) : 0 ≤ s.defect F := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨G,-,h⟩ := hf.cancel_fee hε
  exact (h _ one_ne_zero).le (Eventually.of_forall fun _ => s.fee_pos _)

end Wet

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
