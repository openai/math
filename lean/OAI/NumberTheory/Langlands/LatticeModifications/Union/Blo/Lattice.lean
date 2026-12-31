module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Meet
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mates
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge

/-!
# Lattice calculus at high widths

Though order is only defined by negligible prices, binary meets
and joins are literal, year by year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open PIT Oriel Filter

set_option autoImplicit false

namespace Blo

variable {I : Type} {M : Machine I} {p : Lamps M}
  {s : Station I} {P Q R T : Plate p}

private lemma also (h : Below s P Q) (eq : ∀ i A,
    (p i).gap (P.cut i A) (Q.cut i A) = (p i).gap (R.cut i A) (T.cut i A)) :
    Below s R T := by
  filter_upwards [h] with x hx u m hu
  refine Tendsto.congr' ?_ (hx u m hu)
  exact .of_forall fun i => congrArg (· / _) (eq i (u i))

private lemma self_inf (h : Below s P Q) : Below s P (P ⊓ Q) :=
  also h fun i _ => ((p i).gap_inf ..).symm

private lemma sup_self (h : Below s P Q) : Below s (P ⊔ Q) Q := by
  apply also h
  intro i A
  change _ = (p i).gap (_ ⊔ _) _
  suffices ∀ {X : (p i).C} (W : Sb X), W.proj.push W = ⊥ by
    rw [Lamp.gap_def, Lamp.gap_def, Mor.push_sup, this, sup_bot_eq]
  intro X W
  rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]

lemma refl : Below s P P := (Twin.refl _).1

lemma top : Below s P ⊤ := .of_le fun _ _ => le_top

lemma fst : Below s (P ⊓ Q) P := .of_le fun _ _ => inf_le_left
lemma snd : Below s (P ⊓ Q) Q := .of_le fun _ _ => inf_le_right

lemma inl : Below s P (P ⊔ Q) := .of_le fun _ _ => le_sup_left
lemma inr : Below s Q (P ⊔ Q) := .of_le fun _ _ => le_sup_right

lemma le_inf (h : Below s P Q) (k : Below s P R) : Below s P (Q ⊓ R) :=
  (self_inf h).trans <| (self_inf (fst.trans k)).trans
    (.of_le fun _ _ => inf_le_inf inf_le_right le_rfl)

lemma sup_le (h : Below s P R) (k : Below s Q R) : Below s (P ⊔ Q) R := by
  apply Below.trans _ (sup_self k)
  apply Below.trans _ (sup_self (h.trans inr))
  exact .of_le fun _ _ => sup_le_sup le_rfl le_sup_left

lemma inf_mono (h : Below s P R) (k : Below s Q T) : Below s (P ⊓ Q) (R ⊓ T) :=
  le_inf (fst.trans h) (snd.trans k)

lemma sup_mono (h : Below s P R) (k : Below s Q T) : Below s (P ⊔ Q) (R ⊔ T) :=
  sup_le (h.trans inl) (k.trans inr)

lemma inf_twin (h : Twin s P R) (k : Twin s Q T) : Twin s (P ⊓ Q) (R ⊓ T) :=
  ⟨inf_mono h.1 k.1, inf_mono h.2 k.2⟩

variable {ι : Type*} {a : Finset ι} {j : ι} {f g : ι → Plate p}

lemma meet_le (hj : j ∈ a) : Below s (meet a f) (f j) :=
  .of_le fun _ _ => Finset.inf_le hj

lemma le_meet (h : ∀ i ∈ a, Below s P (f i)) : Below s P (meet a f) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rw [meet_empty]
    exact top
  | @insert j a _ ih =>
    rw [meet_insert]
    exact le_inf (h j (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma meet_mono (h : ∀ i ∈ a, Below s (f i) (g i)) :
    Below s (meet a f) (meet a g) :=
  le_meet fun i hi => (meet_le hi).trans (h i hi)

lemma meet_twin (h : ∀ i ∈ a, Twin s (f i) (g i)) : Twin s (meet a f) (meet a g) :=
  ⟨meet_mono fun i hi => (h i hi).1, meet_mono fun i hi => (h i hi).2⟩

end Blo
end OAI.NumberTheory.Langlands.LatticeModifications.Union
