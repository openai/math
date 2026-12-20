module

public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber

/-!
# Reserving an infinite supply of addresses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set

variable (e : ℕ ↪ ℕ)

lemma agree_image (I : Set ℕ) (x y : TapeBits) :
    Agree (e '' I) x y ↔ Agree I (x ∘ e) (y ∘ e) :=
  ⟨fun h _ hi => h _ ⟨_,hi,rfl⟩, fun h => by rintro _ ⟨i,hi,rfl⟩; exact h i hi⟩

lemma agree_compl_image (I : Set ℕ) (x y : TapeBits) :
    Agree (e '' I)ᶜ x y ↔
      Agree Iᶜ (x ∘ e) (y ∘ e) ∧ Agree (range e)ᶜ x y := by
  constructor
  · exact fun h =>
      ⟨fun _ hi => h _ (by simpa using hi),
        fun _ hi => h _ (fun hm => hi (image_subset_range _ _ hm))⟩
  · rintro ⟨a,b⟩ i hi
    by_cases him : i ∈ range e
    · obtain ⟨j,rfl⟩ := him
      exact a j (fun hj => hi ⟨j,hj,rfl⟩)
    · exact b i him

lemma Gate.comp_rename (g : Gate) (x) : rename e g x ∘ e = g (x ∘ e) :=
  funext fun _ => rename_eval ..

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

def rename : Meter X where
  action := m.action.comp (Gate.rename e)
  dial a := m.dial (a.embDomain e)
  dial_zero := by rw [Finsupp.embDomain_zero, m.dial_zero]
  dial_dist_sq a b := by
    have sub : (a-b).embDomain e = a.embDomain e - b.embDomain e :=
      map_sub (Finsupp.embDomain.addMonoidHom e) a b
    rw [m.dial_dist_sq, ← sub, varianceBits_rename]
  dial_law a := by rw [m.dial_law, varianceBits_rename]
  pos S T g h := by
    rw [embDomain_ones, embDomain_ones]
    refine m.pos _ _ (Gate.rename e g) fun x y => ?_
    rw [Finset.coe_map, Finset.coe_map, agree_image, agree_image,
      Gate.comp_rename, Gate.comp_rename, h]
  neg S T g h := by
    have neg (a : Vec) : (-a).embDomain e = -a.embDomain e :=
      map_neg (Finsupp.embDomain.addMonoidHom e) a
    rw [neg, neg, embDomain_ones, embDomain_ones]
    refine m.neg _ _ (Gate.rename e g) fun x y => ?_
    rw [Finset.coe_map, Finset.coe_map, agree_compl_image, agree_compl_image,
      Gate.comp_rename, Gate.comp_rename, h]
    apply and_congr_right
    intro _
    exact forall₂_congr fun i hi => by rw [Gate.rename_out _ _ _ hi, Gate.rename_out _ _ _ hi]

lemma eval_rename (c : Chamber) :
    (m.rename e).eval c = m.eval (c.rename e) := rfl

end Meter

end OAI.NumberTheory.ShaFiniteness
