module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Dial.Word
public import OAI.NumberTheory.Langlands.UFrame.Real
public import OAI.Analysis.Langlands.Scale

/-!
# Arithmetic of marker decoding

A word decodes to real `x` when represented by a local number
with denominator and inactive sizes Moderate, active reading
`x` up to negligible. Used with two resolutions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Filter _root_.NumberField

variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

/-- Arithmetic window includes scale and precision. -/
structure Radiogram (E : Type) [Field E] [NumberField E] (U : UFrame I) where
  d : Dial E
  K : U.H ℝ
  n : I → ℕ

namespace Radiogram

open Analysis.Langlands

variable (r : Radiogram E U)

abbrev Word := U.Germ fun i => r.d.Word (r.n i)

def N : U.H ℝ := U.cls fun i => (Nat.card (r.d.Word (r.n i)) : ℝ)

lemma N_ge : 1 ≤ r.N := by
  unfold N
  ultra with i
  exact_mod_cast Nat.card_pos

def real (a : I → r.d.Local) : U.H ℝ := U.cls fun i => r.d.real (a i)

def mark (a : I → r.d.Local) : r.Word := U.cls fun i => r.d.mark (r.n i) (a i)

/-- Decode derivative `z` to real `x`. -/
def Decode (z : r.Word) (x : U.H ℝ) : Prop :=
  ∃ (a : I → r.d.Local) (b : I → ℝ), Moderate r.K (U.cls b) ∧
    (∀ᶠ i in U.f, r.d.Paid (a i) (b i)) ∧
    r.mark a = z ∧ Negligible r.K (r.real a - x)




/-- Scalar with controlled active size too. -/
structure Tone (c : I → r.d.Local) : Prop where
  paid : ∃ b, Moderate r.K (U.cls b) ∧ ∀ᶠ i in U.f, r.d.Paid (c i) (b i)
  real : Moderate r.K (r.real c)

namespace Decode

lemma basic (z : I → 𝓞 E) (b : I → ℝ)
    (hb : Moderate r.K (U.cls b)) (hz : ∀ᶠ i in U.f, r.d.r.Small (z i) (b i)) :
    r.Decode (r.mark (r.d.int ∘ z)) (r.real (r.d.int ∘ z)) := by
  refine ⟨_,fun i => 2 + |b i|, ?_, ?_, rfl, by simp⟩
  · have h2 : Moderate r.K 2 := by simpa [one_add_one_eq_two] using
      (moderate_one (s := r.K)).add moderate_one
    have he : 2 + |U.cls b| = U.cls (fun i => 2 + |b i|) := by ultra with i; rfl
    exact he ▸ h2.add hb.abs
  filter_upwards [hz] with i hi
  exact Dial.Paid.int _ (by simp) (fun w hw => (hi w hw).trans (by linarith [le_abs_self (b i)]))

lemma zero : r.Decode 0 0 := by
  have h := basic r (fun _ => 0) (fun _ => 0) moderate_zero
    (Eventually.of_forall (fun _ w _ => by simp))
  convert h using 1
  · unfold mark
    ultra with i; simp
  · unfold real
    ultra with i; simp


variable {r} {z w : r.Word} {x y : U.H ℝ}

lemma add (h : r.Decode z x) (k : r.Decode w y) : r.Decode (z+w) (x+y) := by
  obtain ⟨a,b,hb,ha,rfl,hx⟩ := h
  obtain ⟨c,d,hd,hc,rfl,hy⟩ := k
  have e : r.real (a+c) = r.real a + r.real c := by unfold real; ultra with i; exact map_add _ _ _
  refine ⟨a+c,b*d,hb.mul hd,?_,?_,by rw [e,add_sub_add_comm]; exact hx.add hy⟩
  · filter_upwards [ha,hc] with i hi ki; exact hi.add ki
  · unfold mark; ultra with i; exact map_add _ _ _

lemma neg (h : r.Decode z x) : r.Decode (-z) (-x) := by
  obtain ⟨a,b,hb,ha,rfl,hx⟩ := h
  have e : r.real (-a) = -r.real a := by unfold real; ultra with i; exact map_neg _ _
  refine ⟨-a,b,hb,ha.mono fun _ hi => hi.neg,?_,by rw [e,neg_sub_neg, ← neg_sub]; exact hx.neg⟩
  unfold mark; ultra with i; exact map_neg _ _

lemma sub (h : r.Decode z x) (k : r.Decode w y) : r.Decode (z-w) (x-y) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma alter (h : r.Decode z x) (k : Negligible r.K (x-y)) : r.Decode z y := by
  obtain ⟨a,b,hb,ha,rfl,hx⟩ := h
  exact ⟨a,b,hb,ha,rfl,by simpa using hx.add k⟩

lemma tone (h : r.Decode z x) {c} (k : r.Tone c) :
    r.Decode (r.mark c * z) (r.real c * x) := by
  obtain ⟨a,b,hb,ha,rfl,hx⟩ := h
  obtain ⟨d,hd,hc⟩ := k.paid
  have e : r.real (c*a) = r.real c * r.real a := by unfold real; ultra with i; exact map_mul _ _ _
  refine ⟨c*a,d*b,hd.mul hb,?_,?_,by rw [e,← mul_sub]; exact k.real.mul_negligible hx⟩
  · filter_upwards [hc,ha] with i ki hi; exact ki.mul hi
  · unfold mark; ultra with i; exact map_mul _ _ _

private lemma tiny {b : I → ℝ} (hb : Moderate r.K (U.cls b)) {x : U.H ℝ}
    (hx : Negligible r.K x) :
    U.cls b * |x| * (U.cls b * U.cls b)^r.d.r.dim < 1 := by
  have h := (hb.mul_negligible hx.abs).mul_moderate ((hb.mul hb).pow r.d.r.dim)
  by_contra! hn
  exact not_negligible_one (h.mono (leO_of_le zero_le_one hn))

lemma eq_zero (h : r.Decode z x) (k : Negligible r.K x) : z = 0 := by
  obtain ⟨a,b,hb,ha,rfl,hx⟩ := h
  have hx' : Negligible r.K (r.real a) := by simpa using hx.add k
  have hm := tiny hb hx'
  unfold real at hm
  unfold mark
  ultra [ha,hm] with i hi hm
  have e : a i = 0 := by_contra (fun hn => hm.not_ge (hi.unit_gap hn))
  rw [e,map_zero]

lemma negligible (h : r.Decode 0 x) (k : Negligible r.K (x / r.N)) : Negligible r.K x := by
  obtain ⟨a,b,hb,ha,h0,hx⟩ := h
  have m : Negligible r.K (r.real a / r.N) := by
    have p : ¬ Negligible r.K r.N :=
      fun q => not_negligible_one (q.mono (leO_of_le zero_le_one r.N_ge))
    simpa [sub_div] using (hx.div p).add k
  have hp : 0 < r.N := zero_lt_one.trans_le r.N_ge
  have ht := tiny hb m
  rw [abs_div, abs_of_pos hp, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_one hp] at ht
  have e : r.real a = 0 := by
    unfold N real at ht
    unfold mark at h0
    unfold real
    ultra [ha,h0,ht] with i hi he ht
    have e : a i = 0 := by_contra (fun hn => ht.not_ge (hi.gap hn he))
    rw [e,map_zero]
  simpa [e] using hx

lemma sum {ι : Type} {s : Finset ι} {z : ι → r.Word} {x : ι → U.H ℝ}
    (h : ∀ i ∈ s, r.Decode (z i) (x i)) :
    r.Decode (∑ i ∈ s, z i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero r
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Decode
end Radiogram
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
