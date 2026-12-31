module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Meet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Lattice order at a fixed width

Variant of `../Union/Blo/Lattice` for `OrdLE` (also thanks to `../Oriel/Mates`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza.Cell

open Supply PIT Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

private theorem gap_le_zero {B : Bench} (p : Lamp B) {X : p.C} {U V : Sb X} (h : U ≤ V) :
    p.gap U V = 0 := by
  have z : V.proj.push U = ⊥ := by
    apply le_bot_iff.mp
    rwa [Mor.push_le_iff,Mor.pull_bot,Sb.ker_proj]
  rw [Lamp.gap_def,z]
  apply p.film.isZero
  apply (⊥ : Sb V.quot).incl_monic.cancel.mp
  rw [Mor.aid_seq,Mor.zero_seq, ←Mor.seq_aid ((⊥ : Sb V.quot).incl), ←Mor.range_le_ker_iff,
    Sb.range_incl]
  exact bot_le

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {x : Qty} {s : Station I} {P Q R : Plate p}

theorem of_le (h : ∀ i A, P.cut i A ≤ Q.cut i A) : OrdLE s x P Q :=
  fun _ _ _ => by
    apply tendsto_const_nhds.congr
    intro i
    rw [show (p i).ν _ = 0 from gap_le_zero (p i) (h i _)]
    simp

theorem trans (h : OrdLE s x P Q) (k : OrdLE s x Q R) : OrdLE s x P R := by
  intro A m ha
  let g := fun P Q : Plate p => fun i =>
    (p i).gap (P.cut i (A i)) (Q.cut i (A i)) / s.unit m i
  have pos : ∀ i, 0 ≤ s.unit m i := fun i => ((s.s i).unit_pos _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := g P Q + g Q R) ?_ ?_ ?_
  · exact add_zero (0 : ℝ) ▸ (Tendsto.add (h A m ha) (k A m ha))
  · exact fun i => div_nonneg ((p i).gap_nonneg ..) (pos i)
  · intro i
    dsimp only [g, Pi.add_apply]
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((p i).gap_triangle ..) (pos i)


variable {T : Plate p}


private lemma also (h : OrdLE s x P Q) (eq : ∀ i A,
    (p i).gap (P.cut i A) (Q.cut i A) = (p i).gap (R.cut i A) (T.cut i A)) :
    OrdLE s x R T := by
  intro u m hu
  refine Tendsto.congr' ?_ (h u m hu)
  exact .of_forall fun i => congrArg (· / _) (eq i (u i))

private lemma self_inf (h : OrdLE s x P Q) : OrdLE s x P (P ⊓ Q) :=
  also h fun i _ => ((p i).gap_inf ..).symm

private lemma sup_self (h : OrdLE s x P Q) : OrdLE s x (P ⊔ Q) Q := by
  apply also h
  intro i A
  change _ = (p i).gap (_ ⊔ _) _
  suffices ∀ {X : (p i).C} (W : Sb X), W.proj.push W = ⊥ by
    rw [Lamp.gap_def, Lamp.gap_def, Mor.push_sup, this, sup_bot_eq]
  intro X W
  rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]

lemma refl : OrdLE s x P P := of_le fun _ _ => le_rfl

lemma top : OrdLE s x P ⊤ := of_le fun _ _ => le_top

lemma fst : OrdLE s x (P ⊓ Q) P := of_le fun _ _ => inf_le_left
lemma snd : OrdLE s x (P ⊓ Q) Q := of_le fun _ _ => inf_le_right

lemma inl : OrdLE s x P (P ⊔ Q) := of_le fun _ _ => le_sup_left
lemma inr : OrdLE s x Q (P ⊔ Q) := of_le fun _ _ => le_sup_right

lemma le_inf (h : OrdLE s x P Q) (k : OrdLE s x P R) : OrdLE s x P (Q ⊓ R) :=
  trans (self_inf h) <| trans (self_inf (trans fst k))
    (of_le fun _ _ => inf_le_inf inf_le_right le_rfl)

lemma sup_le (h : OrdLE s x P R) (k : OrdLE s x Q R) : OrdLE s x (P ⊔ Q) R := by
  apply trans _ (sup_self k)
  apply trans _ (sup_self (trans h inr))
  exact of_le fun _ _ => sup_le_sup le_rfl le_sup_left

lemma inf_mono (h : OrdLE s x P R) (k : OrdLE s x Q T) : OrdLE s x (P ⊓ Q) (R ⊓ T) :=
  le_inf (trans fst h) (trans snd k)

lemma sup_mono (h : OrdLE s x P R) (k : OrdLE s x Q T) : OrdLE s x (P ⊔ Q) (R ⊔ T) :=
  sup_le (trans h inl) (trans k inr)

variable {ι : Type*} {a : Finset ι} {j : ι} {f g : ι → Plate p}

lemma le_meet (h : ∀ i ∈ a, OrdLE s x P (f i)) : OrdLE s x P (meet a f) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rw [meet_empty]
    exact top
  | @insert j a _ ih =>
    rw [meet_insert]
    exact le_inf (h j (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Piazza.Cell
end OAI.NumberTheory.Langlands.LatticeModifications
