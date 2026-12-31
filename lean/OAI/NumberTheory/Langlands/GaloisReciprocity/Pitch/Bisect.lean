module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore

/-!
# Prices average under bisection

To bound them, it suffices to bound them on mini boxes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Bisect

open ArithmeticIntersections

def half (a : Arc) : Bool → Arc
  | false => ⟨a.lo, (a.lo + a.hi)/2, by linarith [a.lt], by linarith [a.lt,a.short]⟩
  | true => ⟨(a.lo + a.hi)/2, a.hi, by linarith [a.lt], by linarith [a.lt,a.short]⟩

lemma len_half (a : Arc) (i) : (half a i).len = a.len / 2 := by
  cases i <;> simp only [FBand.len, half] <;> ring

lemma le_half (a : Arc) (i) : half a i ≤ a := by
  rw [FBand.le_iff]; cases i <;> simp [half] <;> linarith [a.lt]

def sub (b : Box) (i : Bool) : Box := b.withBand (half b.band i)

lemma partition (K : Sky) (d : Side) (b : Box) :
    (box K d b).Partition (fun i => box K d (sub b i)) where
  side _ := rfl
  mask i := Filter.Eventually.of_forall fun z => by
    by_cases h : z.1.toAdd ∈ (half b.band i).region
    · have h' : z.1.toAdd ∈ b.band.region :=
        Set.Ioc_subset_Ioc (le_half b.band i).1 (le_half b.band i).2 h
      simp [box_thick, Box.profile_apply, sub, h, h']
    · simp [box_thick, Box.profile_apply, sub, h]
  ae := Filter.Eventually.of_forall fun z => by
    simp [box_thick, Box.profile_apply, sub, half, FBand.region]
    have := b.band.lt
    split_ifs <;> grind

end Bisect

open Bisect

/-- Price averages under arc bisection. -/
def Bisects (f : Box → ℝ) : Prop :=
  ∀ b, f (sub b false) + f (sub b true) = 2 * f b

namespace Bisects

variable {f g : Box → ℝ}

lemma add (h : Bisects f) (k : Bisects g) : Bisects (fun b => f b + g b) :=
  fun b => by rw [add_add_add_comm,h b,k b,mul_add]

lemma sub' (h : Bisects f) (k : Bisects g) : Bisects (fun b => f b - g b) :=
  fun b => by rw [sub_add_sub_comm,h b,k b,mul_sub]

lemma mini (h : Bisects f) (s : Scale) {b : Box} (hb : s.d ≤ b.band.len) :
    ∃ b' : Box, b'.age = b.age ∧ b'.band ≤ b.band ∧ s.Mini b'.band ∧ f b ≤ f b' := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b.band.len / s.d)
  rw [div_lt_iff₀ s.d_pos] at hn
  induction n generalizing b with
  | zero => simp at hn; exact False.elim ((b.band.len_pos).not_gt hn)
  | succ n ih =>
    by_cases he : b.band.len ≤ 2 * s.d
    · exact ⟨b,rfl,le_rfl,⟨hb,he⟩,le_rfl⟩
    have : ∃ i, f b ≤ f (sub b i) := by
      by_contra! hn
      linarith [hn false, hn true, h b]
    obtain ⟨i,hi⟩ := this

    push_cast at hn
    have hl : (sub b i).band.len = b.band.len / 2 := len_half _ _
    obtain ⟨a,ha,hba,hm,hf⟩ := ih (b := sub b i) (by linarith) (by linarith)
    exact ⟨a,ha,hba.trans (le_half _ _),hm,hi.trans hf⟩

end Bisects

lemma Scale.Mid.subset {s : Scale} {a b : Box}
    (hb : s.Mid b) (age : a.age = b.age) (band : a.band ≤ b.band) :
    s.Mid a where
  left := hb.left.trans band.1
  right := band.2.trans hb.right
  lower := by
    rw [age]
    exact hb.lower.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr band.1) b.pos.le)
  upper := by
    rw [age]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr band.2) b.pos.le).trans hb.upper


open Filter

lemma Frame.Mid.mini {I : Type} {U : UFrame I} {s : Frame U} {b : I → Box}
    (h : s.Mid b) (hb : ∀ᶠ i in U.f, (s i).d ≤ (b i).band.len)
    {f : I → Box → ℝ} (hf : ∀ᶠ i in U.f, Bisects (f i)) :
    ∃ b' : I → Box, s.Mid b' ∧ s.Mini (fun i => (b' i).band) ∧
      (∀ᶠ i in U.f, (b' i).age = (b i).age ∧ (b' i).band ≤ (b i).band) ∧
      (U.cls fun i => f i (b i)) ≤ U.cls fun i => f i (b' i) := by
  have : ∀ᶠ i in U.f, ∃ c : Box, c.age = (b i).age ∧ c.band ≤ (b i).band ∧
      (s i).Mini c.band ∧ f i (b i) ≤ f i c := by
    filter_upwards [hb,hf] with i hi hfi
    exact hfi.mini _ hi
  have ne : Nonempty Box := ⟨b this.exists.choose⟩
  obtain ⟨c,hc⟩ := U.eventually_exists.mp this
  refine ⟨c,?_,hc.mono (fun _ hi => hi.2.2.1),hc.mono (fun _ hi => ⟨hi.1,hi.2.1⟩),?_⟩
  · filter_upwards [h,hc] with i hi hci
    exact hi.subset hci.1 hci.2.1
  · exact hc.mono (fun _ hi => hi.2.2.2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
