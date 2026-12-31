module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Kick
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Radiogram.Decode
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Focus.Colors

/-!
# Grid differences decode linearly

Two samples with the same palette colour(s).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Analysis.Langlands
open Filter _root_.NumberField Focus
variable {I : Type} {U : UFrame I} {X : I → Type}

variable (U) in
/-- Difference across couple, exposed only to tactics via explicit unfolding. -/
def delta {A : I → Type} [∀ i, Sub (A i)] (z : Couple X)
    (a : ∀ i, X i → A i) : U.Germ A :=
  U.cls fun i => a i (z i).1 - a i (z i).2

lemma delta_zero {A : I → Type} [∀ i, AddCommGroup (A i)] (z : Couple X)
    (a : ∀ i, X i → A i) :
    delta U z a = 0 ↔ ∀ᶠ i in U.f, a i (z i).1 = a i (z i).2 := by
  unfold delta
  constructor
  · intro h; ultra [h] with i hi; exact sub_eq_zero.mp hi
  · intro h; ultra [h] with i hi; exact sub_eq_zero.mpr hi

lemma negl_lt_one {k x : U.H ℝ} (h : Negligible k x) : |x| < 1 :=
  not_le.mp (fun hx => not_negligible_one (h.abs.mono (leO_of_le zero_le_one hx)))

namespace Focus

variable (c : Focus U)

def read (G : I → ℕ+) (d : U.Germ (fun i => ZMod (G i))) (x : U.H ℝ) : Prop :=

  ∃ a : I → ℤ, (U.cls fun i => (a i : ZMod (G i))) = d ∧
    Negligible c.K ((U.cls fun i => (a i : ℝ)) - x)

namespace read

lemma zero (G) : c.read G 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · ultra with i; simp
  · simp; exact negligible_zero

variable {c} {G : I → ℕ+} {d e : U.Germ (fun i => ZMod (G i))} {x y : U.H ℝ}

lemma add (h : c.read G d x) (k : c.read G e y) : c.read G (d+e) (x+y) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b, ?_, ?_⟩
  · ultra with i; simp
  · have t : U.cls (fun i => ((a+b) i : ℝ)) =
        U.cls (fun i => (a i : ℝ)) + U.cls (fun i => (b i : ℝ)) := by ultra with i; simp
    rw [t,add_sub_add_comm]
    exact ha.add hb

lemma sub (h : c.read G d x) (k : c.read G e y) : c.read G (d-e) (x-y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply h.add
  obtain ⟨a,rfl,ha⟩ := k
  refine ⟨-a, ?_, ?_⟩
  · ultra with i; simp
  · have t : U.cls (fun i => ((-a) i : ℝ)) = - U.cls (fun i => (a i : ℝ)) := by
      ultra with i; simp
    rw [t, neg_sub_neg, ← neg_sub]
    exact ha.neg

lemma eq_zero (h : c.read G d x) (k : Negligible c.K x) : d = 0 := by
  obtain ⟨a,rfl,ha⟩ := h
  have t := negl_lt_one (ha.add k)
  rw [sub_add_cancel] at t
  ultra [t] with i hi
  have : |a i| < 1 := by exact_mod_cast hi
  rw [abs_lt] at this
  rw [show a i = 0 by omega]; simp

lemma negligible (h : c.read G 0 x)
    (k : Negligible c.K (x / U.cls fun i => (G i : ℝ))) :
    Negligible c.K x := by
  obtain ⟨a,ha,hx⟩ := h
  let g := U.cls fun i => (G i : ℝ)
  have hg : 1 ≤ g := by unfold g; ultra with i; exact_mod_cast (G i).pos
  have hp : 0 < g := zero_lt_one.trans_le hg
  have t := negl_lt_one ((hx.div (y := g)
    (fun n => not_negligible_one (n.mono (leO_of_le zero_le_one hg)))).add k)
  change |_ + x / g| < _ at t
  rw [← add_div, sub_add_cancel, abs_div, abs_of_pos hp, div_lt_one hp] at t
  have e : U.cls (fun i => (a i : ℝ)) = 0 := by
    unfold g at t
    ultra [ha,t] with i hi hti
    by_cases h : a i = 0
    · simp [h]
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
      exact (hti.not_ge (by
        exact_mod_cast Int.le_of_dvd (abs_pos.mpr h) (by simpa using hi))).elim
  simpa [e] using hx.neg

lemma sum {ι : Type} {s : Finset ι} {f : ι → U.Germ (fun i => ZMod (G i))} {x : ι → U.H ℝ}
    (h : ∀ i ∈ s, c.read G (f i) (x i)) :
    c.read G (∑ i ∈ s, f i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero c G
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma alter (h : c.read G d x) (k : Negligible c.K (x-y)) : c.read G d y := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨a,rfl,by simpa using ha.add k⟩

end read

lemma readFloor (G : I → ℕ+) (f : ∀ i, X i → ℝ) :
    ∀ᶠ z in c.same X, c.read G (delta U z (fun i x => (⌊f i x⌋ : ZMod (G i))))
      (delta U z f) := by
  have b (x : ∀ i, X i) : Moderate c.K (U.cls fun i => (⌊f i (x i)⌋ : ℝ) - f i (x i)) := by
    apply moderate_one.mono
    apply leO_of_abs_le
    ultra with i
    rw [abs_one, abs_le]
    constructor <;> linarith [Int.floor_le (f i (x i)),Int.lt_floor_add_one (f i (x i))]

  filter_upwards [c.lock (fun i x => (⌊f i x⌋ : ℝ) - f i x) b] with z hz
  refine ⟨fun i => ⌊f i (z i).1⌋ - ⌊f i (z i).2⌋, ?_, ?_⟩
  · unfold delta; ultra with i; simp
  · convert hz using 1
    unfold delta; ultra with i
    push_cast; ring

lemma readVal (G : I → ℕ+) (f : ∀ i, X i → ZMod (G i)) (z : Couple X) :
    c.read G (delta U z f) (delta U z fun i x => ((f i x).val : ℝ)) := by
  refine ⟨fun i => (f i (z i).1).val - (f i (z i).2).val, ?_, ?_⟩
  · unfold delta; ultra with i; simp
  · apply negligible_zero.mono
    apply leO_of_abs_le
    unfold delta; ultra with i; simp

end Focus
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
