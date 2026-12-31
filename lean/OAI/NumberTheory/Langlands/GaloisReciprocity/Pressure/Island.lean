module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Basin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Cartogram

/-!
# A related branch of leaves and its capped metric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}

section
variable {p : ℕ} [Fact p.Prime] (K : LExt p)

lemma cap_inv (q) (g : K.G) : K.cap q g⁻¹ = K.cap q g := by
  simp [LExt.cap, LExt.whole]

lemma cap_mul (q) (g h : K.G) :
    min (K.cap q g) (K.cap q h) ≤ K.cap q (g*h) := by
  rcases min_le_iff.mp (Ram.min_le_contact_mul (K:=ℚ_[p]) (L:=K) g h) with he|he
  · exact (min_le_left ..).trans (Ram.clip_mono le_rfl he)
  · exact (min_le_right ..).trans (Ram.clip_mono le_rfl he)

lemma cap_one_eq {g : K.G} (hg : g ∈ K.tail 0) : K.cap 1 g = K.ht 1 :=
  K.cap_of_left zero_lt_one (left_one K ▸ hg)

lemma cap_high {q} (hq : 1 ≤ q) {g : K.G} (hg : g ∈ K.tail 0) :
    K.ht 1 ≤ K.cap q g :=
  (cap_one_eq K hg).symm.trans_le (Ram.clip_mono (K.ht_strict.monotone hq) le_rfl)

end

namespace Leaf

open ArithmeticIntersections

variable (α : Localizer p) (c : I → Leaf F Z) (q : ℝ)

structure Island : Prop where
  sea i j : (c i).Related α (c j)
  inj i j : (c i).x = (c j).x → (c i).g = (c j).g → i = j

structure Level : Prop where
  low : 0 ≤ q
  slope : 1 ≤ q ∨ ∀ i j, (c i).x = (c j).x



def flat (i j : I) : Prop := (c i).x = (c j).x

abbrev arc (i j : I) := turn α (c i) (c j)

def tight (i j : I) : Prop := (c i).x = (c j).x ∧ arc α c i j ∈ (basin F α).tail q

def bar (i j : I) :=
  if (c i).x = (c j).x then
    scale p (c i).x * (basin F α).cap q (arc α c i j)
  else d (bank F α) (c i) (c j)

variable {α c q}

lemma level_one : Level c 1 := ⟨zero_le_one,.inl le_rfl⟩

lemma level_high {q} (hq : 1 ≤ q) : Level c q :=
  ⟨zero_le_one.trans hq,.inl hq⟩

lemma tight_bar (hq : 0 ≤ q) {i j} (e : tight α c q i j) :
    bar α c q i j = scale p (c i).x * (basin F α).ht q := by
  rw [bar,ite_eq_left e.1,(basin F α).cap_of_tail hq e.2]

lemma bar_nonneg (hq : 0 ≤ q) (i j) : 0 ≤ bar α c q i j := by
  unfold bar
  split
  · exact mul_nonneg (scale_pos ..).le ((basin F α).cap_nonneg hq _)
  · exact Price.contact_nonneg ..

namespace Island

variable (h : Island α c)
include h

def blocks (q : ℝ) : Setoid I where
  r := tight α c q
  iseqv := by
    refine ⟨fun i => ⟨rfl,by simp [arc]⟩,?_,?_⟩
    · intro i j e
      exact ⟨e.1.symm, by rw [arc,(h.sea _ _).turn_inv]; exact inv_mem e.2⟩
    · intro i j k e f
      exact ⟨e.1.trans f.1,by
        rw [arc,(h.sea i j).turn_trans (h.sea j k)]
        exact mul_mem f.2 e.2⟩

lemma arc_inj (i : I) {j k} (hx : (c j).x = (c k).x)
    (he : arc α c i j = arc α c i k) : j = k := by
  rw [arc,arc,← (inc_inj F α).eq_iff,(h.sea _ _).inc_turn,(h.sea _ _).inc_turn,rot,rot] at he
  exact h.inj j k hx (inv_injective (mul_right_cancel he))

lemma arc_ne {i j} (hx : (c i).x = (c j).x) (ne : i ≠ j) : arc α c i j ≠ 1 :=
  (h.sea ..).turn_ne (ne ∘ h.inj _ _ hx)

lemma lower (q : ℝ) (i j : I) (ne : i ≠ j) :
    bar α c q i j ≤ d (bank F α) (c i) (c j) := by
  unfold bar
  split
  · rename_i hx
    rw [(h.sea _ _).d_eq hx,(basin F α).cap_of_ne q (h.arc_ne hx ne)]
    exact mul_le_mul_of_nonneg_left (min_le_right ..) (scale_pos ..).le
  · exact le_rfl

lemma across (hq : 0 ≤ q) {i j} (he : ¬tight α c q i j) :
    d (bank F α) (c i) (c j) = bar α c q i j := by
  unfold bar
  split
  · rename_i hx
    rw [(h.sea _ _).d_eq hx,(basin F α).cap_outside hq]
    exact fun e => he ⟨hx,e⟩
  · rfl

lemma symm (q : ℝ) (i j : I) : bar α c q i j = bar α c q j i := by
  rw [bar,bar]
  split
  · rename_i hx
    rw [ite_eq_left hx.symm,arc,(h.sea _ _).turn_inv,cap_inv,hx]
  · rename_i hx
    rw [ite_eq_right (Ne.symm hx),d_comm]

lemma ultra_flat (q : ℝ) {i j k} (e : (c i).x = (c j).x) (f : (c j).x = (c k).x) :
    min (bar α c q i j) (bar α c q j k) ≤ bar α c q i k := by
  rw [bar,ite_eq_left e,bar,ite_eq_left f,bar,ite_eq_left (e.trans f),e,← mul_min_of_nonneg _ _ (scale_pos ..).le,
    arc,arc,arc,(h.sea i j).turn_trans (h.sea j k), min_comm]
  exact mul_le_mul_of_nonneg_left (cap_mul ..) (scale_pos ..).le

variable [LExt.Theory p]

lemma shift (q : ℝ) {i j} (hx : (c i).x < (c j).x) :
    bar α c q i j = scale p (c i).x * (basin F α).ht 1 := by
  rw [bar,ite_eq_right hx.ne,(h.sea _ _).d_lt hx]

lemma upward_one {i j} (hx : (c i).x ≤ (c j).x) :
    bar α c 1 i j = scale p (c i).x * (basin F α).ht 1 := by
  rcases hx.eq_or_lt with e|e
  · rw [bar,ite_eq_left e,cap_one_eq _ (by exact (h.sea _ _).tail e)]
  · exact h.shift _ e

lemma flat_high (hq : 1 ≤ q) {i j} (e : (c i).x = (c j).x) :
    scale p (c i).x * (basin F α).ht 1 ≤ bar α c q i j := by
  rw [bar,ite_eq_left e]
  exact mul_le_mul_of_nonneg_left (cap_high _ hq ((h.sea _ _).tail e)) (scale_pos ..).le

omit h [LExt.Theory p] in
private lemma shifted_le {x y : ℝ} (e : x ≤ y) :
    scale p x * (basin F α).ht 1 ≤ scale p y * (basin F α).ht 1 :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr e) (logP_pos p).le)
    ((basin F α).ht_nonneg zero_le_one)


private lemma ultra_half (hq : 1 ≤ q) {i j k} (e : (c i).x ≤ (c k).x) :
    min (bar α c q i j) (bar α c q j k) ≤ bar α c q i k := by
  have hs : scale p (c i).x * (basin F α).ht 1 ≤ bar α c q i k :=
    e.eq_or_lt.elim (h.flat_high hq) (fun he => (h.shift q he).ge)
  rcases lt_trichotomy (c i).x (c j).x with f|f|f
  · rw [h.shift q f]
    exact (min_le_left ..).trans hs
  · rcases e.eq_or_lt with he|he
    · exact h.ultra_flat _ f (f.symm.trans he)
    have hj := f ▸ he
    rw [h.shift q hj,← f]
    exact (min_le_right ..).trans hs
  · rw [h.symm q i j,h.shift q f]
    exact (min_le_left ..).trans ((shifted_le f.le).trans hs)

lemma cap (hl : Level c q) : Cap (bar α c q) := by
  refine ⟨h.symm _,bar_nonneg hl.low,fun i j k => ?_⟩
  rcases hl.slope with hq|he
  · rcases le_total (c i).x (c k).x with he|he
    · exact h.ultra_half hq he
    rw [h.symm q i j,h.symm q j k,h.symm q i k,min_comm]
    exact h.ultra_half hq he
  exact h.ultra_flat _ (he ..) (he ..)

end Island
end Leaf
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
