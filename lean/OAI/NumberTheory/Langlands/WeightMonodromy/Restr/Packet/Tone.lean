module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Digit
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RampLevels
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Tone: digit cue scaled by its own span

Cutting off a bottom digit segment projects the tone to a tone exactly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick Set

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  (f : Nat.Primes → ℝ → L)

def tone (q w) := (whistle f q w).scale w

namespace Meter

variable {f} {d D : ℝ} (m : Meter d D f)
include m

lemma gt_tone (q) {w} (hw : w ∈ Icc 0 D) (t : ℝ) :
    (tone f q w).gt t = if t < 0 then ⊤ else f q (w-t) := by
  rw [tone,whistle]
  rcases hw.1.eq_or_lt with rfl|hw'
  · rw [Score.scale_zero, Score.zero_def, Score.gt_constant]
    split
    · rfl
    · exact (m.low q (by linarith)).symm
  rw [Score.gt_scale _ hw']
  rcases lt_or_ge t 0 with ht|ht
  · rw [ite_eq_left ht, Score.gt_ramp, ite_eq_left (div_neg_of_neg_of_pos ht hw')]
  rw [ite_eq_right ht.not_gt]
  rcases le_or_gt t w with he|he
  · have hz : 1-t/w ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hw').mpr he), sub_le_self _ (div_nonneg ht hw.1)⟩
    have e := (m.ramp q hw).gt hz
    rw [sub_sub_cancel,sub_mul,one_mul,div_mul_cancel₀ _ hw'.ne'] at e
    exact e
  · rw [m.low q (sub_nonpos.mpr he.le)]
    refine bot_unique ((Score.gt_antitone _ ((one_le_div hw').mpr he.le)).trans_eq ?_)
    exact Score.gt_ramp_one _

lemma retune (q) {w} (hw : 0 ≤ w) (T : ℝ) :
    (tone f q w).scale (T / w) = (whistle f q w).scale T := by
  rcases hw.eq_or_lt with rfl|hw'
  · have e : (fun t => f q (t*0)) = fun _ => ⊥ := funext fun _ => by
      rw [mul_zero]; exact m.low q le_rfl
    rw [div_zero,Score.scale_zero,whistle,e,ramp_bot,Score.zero_scale]
  rcases le_total T 0 with ht|ht
  · rw [Score.scale_neg_or_zero _ (div_nonpos_of_nonpos_of_nonneg ht hw), Score.scale_neg_or_zero _ ht]
  · rw [tone, Score.scale_scale _ hw (div_nonneg ht hw), div_mul_cancel₀ _ hw'.ne']

end Meter
end

lemma Images.tone {G : Ac} [Abel G] [Measured G] [LengthComplete G] {x y : G}
    {p : Mor x y} (hp : p.Epic)
    {f : Nat.Primes → ℝ → Sb x} {g : Nat.Primes → ℝ → Sb y}
    {d D D' k : ℝ} (mf : Meter d D f) (mg : Meter d D' g) (q)
    (h : ∀ w, p.push (f q w) = g q (w-k)) {w}
    (hw : w ∈ Icc 0 D') (hw' : w+k ∈ Icc 0 D) (T : ℝ) :
    Images p ((tone f q (w+k)).scale (T/w)) ((whistle g q w).scale T) := by
  rw [← mg.retune q hw.1 T]
  refine Images.scale ?_ hp _
  intro t
  rw [mf.gt_tone q hw', mg.gt_tone q hw]
  split
  · simpa using hp.range
  · rw [h,sub_right_comm,add_sub_cancel_right]

private lemma scale_sup {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (a b : Score L) (T : ℝ) :
    (a ⊔ b).scale T = a.scale T ⊔ b.scale T := by
  rcases le_or_gt T 0 with ht|ht
  · simp [Score.scale_neg_or_zero _ ht]
  · exact Score.ext_gt fun t => by rw [Score.gt_scale _ ht,Score.gt_sup,Score.gt_sup,
      Score.gt_scale _ ht,Score.gt_scale _ ht]

lemma Meter.pack_scaled_support {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {f : Nat.Primes → ℝ → L} {d D} (m : Meter d D f) (δ) (t : ℝ) :
    pack f (t • δ) = δ.support.sup (fun q => f q (t * δ q)) := by
  rw [m.pack_iSup]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases h : q ∈ δ.support
    · exact Finset.le_sup (f := fun q => f q (t * δ q)) h
    · rw [Finsupp.notMem_support_iff.mp h,mul_zero,m.low q le_rfl]
      exact bot_le
  · exact Finset.sup_le fun q _ => le_iSup (fun q => f q (t * δ q)) q

lemma certify_pack {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {f : Nat.Primes → ℝ → L} {g : Nat.Primes → ℝ → M}
    {d D} (mf : Meter d D f) (mg : Meter d D g)
    {c : Score L → Score M → Prop} (zero : c 0 0)
    (sup : ∀ {x y x' y'}, c x x' → c y y' → c (x ⊔ y) (x' ⊔ y'))
    (δ : Digits) (T : ℝ)
    (h : ∀ q, c ((whistle f q (δ q)).scale T) ((whistle g q (δ q)).scale T)) :
    c ((Score.ramp (fun t => pack f (t • δ))).scale T)
      ((Score.ramp (fun t => pack g (t • δ))).scale T) := by
  simp only [mf.pack_scaled_support,mg.pack_scaled_support]
  induction δ.support using Finset.induction with
  | empty => simpa [ramp_bot]
  | insert q s _ ih =>
    simp only [Finset.sup_insert]
    have aux {A : Type} [CompleteLattice A] [Ranked A] [CutOK A] (x y : ℝ → A) :
        (Score.ramp (fun t => x t ⊔ y t)).scale T =
        (Score.ramp x).scale T ⊔ (Score.ramp y).scale T :=
      (congrArg (Score.scale · T) (Score.ramp_sup x y)).trans (scale_sup ..)
    rw [aux (fun t => f q (t * δ q)),aux (fun t => g q (t * δ q))]
    exact sup (h q) ih

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
