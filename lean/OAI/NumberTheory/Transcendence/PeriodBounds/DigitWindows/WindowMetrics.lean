module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MacroscopicWindows
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Window
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.MetricContractions
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalPreservation
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalRestriction

/-!
# Windows, metrics and the narrow stratosphere
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace LimitStates
open DigitWindows Filter

section
variable {ι : Type*} [Digit] [Arena.Facts] {B : Batch ι} {I : Type} [Finite I]
  {X Y Z : ι → DigitBand I}

/-! ## Metric -/
namespace Obj

lemma sq_retag (h : ∀ᶠ i in B.U, X i = Y i) (a b : MDeck B X) :
    (a.retag Y).sq (b.retag Y) = a.sq b := by
  rw [← (a.shows.retag h).sq_eq (b.shows.retag h), ← a.shows.sq_eq b.shows]
  refine B.eval_congr ?_
  filter_upwards [h] with i hi
  dsimp only [Raw.retag]
  beta_reduce
  rw [← hi]
  simp only [DigitBand.retag_self]

lemma sq_bits (p : ∀ᶠ i in B.U, (X i).Widths (Y i) (Z i)) (a b : MDeck B X) :
    (lowBits Y a).sq (lowBits Y b) + (highBits Z a).sq (highBits Z b) ≤ a.sq b := by
  obtain ⟨_,e,q⟩ := exists_patch p
  simp only [lowBits_patch e q, highBits_patch e q]
  exact (sq_grade (fun i => (q i).good) ..).trans_eq (sq_retag e a b)

lemma sq_lowBits (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) (a b : MDeck B X) :
    (lowBits Y a).sq (lowBits Y b) ≤ a.sq b :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans
    (sq_bits (h.mono fun _ hi => hi.widths_lo) a b)

lemma sq_highBits (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) (a b : MDeck B X) :
    (highBits Y a).sq (highBits Y b) ≤ a.sq b :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans
    (sq_bits (h.mono fun _ hi => hi.widths_hi) a b)

lemma sq_window (h : ∀ᶠ i in B.U, Y i ≤ X i) (a b : MDeck B X) :
    (a.window Y).sq (b.window Y) ≤ a.sq b :=
  (sq_lowBits (h.mono fun _ hi => (DigitBand.finish hi).widths.lo) ..).trans
    (sq_highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _)) a b)

end Obj

/-! ## Tuning -/
namespace Tuned
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

-- Across ribbons which might coincide only on part of the index set.
omit [Arena.Facts] [Finite I] in
private def twist (J K : DigitBand I) : Labels J × Labels K ≃+ Labels K × Labels J := by
  classical
  exact if h : K = J then h.symm ▸ AddEquiv.refl _ else AddEquiv.prodComm

omit [Arena.Facts] [Finite I] in
private lemma twist_same (J : DigitBand I) : twist J J = AddEquiv.refl _ :=
  dite_eq_left rfl

private lemma twist_gradeQ {J K : DigitBand I} (h : J = K) {A : Arena}
    (x : A (Labels J)) (y : A (Labels K)) :
    Arena.gradeQ (twist J K).toEquiv (x ⊠ y) = DigitBand.retag K x := by
  cases h
  rw [twist_same, DigitBand.retag_self, ← run_id (x ⊠ y)]
  exact Arena.gradeQ_pack _ x y

lemma retag (h : ∀ᶠ i in B.U, X i = Y i) :
    Tuned (Obj.retag Y : MDeck B X → _) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (MDeck B Y))
  let e i := (twist (X i) (Y i)).toEquiv
  have t : Tile e := fun i => GoodChart.of_addEquiv _
  have u (a : MDeck B X) : Obj.retag Y a = Obj.gradeQ e (a.pack b) := by
    refine (a.shows.retag h).unique
      (((a.shows.pack b.shows).gradeQ t).congr_eventually ?_) rfl
    exact h.mono fun _ hi => twist_gradeQ hi _ _
  rw [funext u]
  exact (gradeQ t).comp (pack_right b)

lemma lowBits (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) :
    Tuned (Obj.lowBits Y : MDeck B X → _) := by
  obtain ⟨_,e,q⟩ := Obj.exists_patch (h.mono fun _ hi => hi.widths_lo)
  rw [funext (Obj.lowBits_patch e q)]
  exact (gradeQ (fun i => (q i).good)).comp (retag e)

lemma highBits (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) :
    Tuned (Obj.highBits Y : MDeck B X → _) := by
  obtain ⟨_,e,q⟩ := Obj.exists_patch (h.mono fun _ hi => hi.widths_hi)
  rw [funext (Obj.highBits_patch e q)]
  exact (gradeK (fun i => (q i).good)).comp (retag e)

lemma window (h : ∀ᶠ i in B.U, Y i ≤ X i) :
    Tuned (Obj.window Y : MDeck B X → _) :=
  (lowBits (h.mono fun _ hi => (DigitBand.finish hi).widths.lo)).comp
    (highBits (.of_forall fun _ => .of_le (DigitBand.high_le _ _)))

end Tuned

/-! ## Forward and back -/
namespace Obj

variable (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) {a : MDeck B X}
include h

lemma forward_down {u : ℝ} (ha : a ≤ anchor B _ u) :
    forward (fun i => down (X i) (Y i)) u a = a.lowBits Y := by
  apply le_antisymm
  · exact (le_lowBits h).mpr (map_forward (.addHom _) ..)
  apply (map_down h a).le_forward
  rw [← lowBits_anchor h]
  exact lowBits_mono h ha

lemma back_up {l : ℝ} (ha : anchor B _ l ≤ a) :
    back (fun i => up (Y i) (X i)) l a = a.highBits Y := by
  apply le_antisymm
  · apply (map_up h a).back_le
    rw [← highBits_anchor h]
    exact highBits_mono h ha
  exact (highBits_le h).mpr (map_back (.addHom _) ..)

end Obj
end

/-! ## Bridge to narrow API -/
namespace Batch

variable {ι : Type} [Digit] [Arena.Facts] (B : Batch ι)
  {I : Type} [Finite I] {X Y : ι → DigitBand I} [B.Slender X] [B.Slender Y]
  {l u : ℝ} (g : l < u)

local notation "T" => B.stratos l u g

lemma lowBits_val (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) (a : (T).Deck X) :
    ((T).lowBits Y a).val = a.val.lowBits Y :=
  (B.forward_val ..).trans (Obj.forward_down h a.property.upper)

lemma highBits_val (h : ∀ᶠ i in B.U, (Y i).Shorter (X i)) (a : (T).Deck X) :
    ((T).highBits Y a).val = a.val.highBits Y :=
  (B.back_val ..).trans (Obj.back_up h a.property.lower)

lemma window_val (h : ∀ᶠ i in B.U, Y i ≤ X i) (a : (T).Deck X) :
    ((T).window Y a).val = a.val.window Y := by
  rw [LabelOperators.window, Obj.window,
    B.lowBits_val g (h.mono fun _ hi => (DigitBand.finish hi).widths.lo),
    B.highBits_val g (.of_forall fun _ => .of_le (DigitBand.high_le _ _))]

end Batch

end LimitStates

end OAI.NumberTheory.Transcendence.PeriodBounds
