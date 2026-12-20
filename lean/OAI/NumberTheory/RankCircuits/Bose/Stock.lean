module

public import OAI.NumberTheory.RankCircuits.Bose.Device

/-! # Reusable devices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device
variable [CommSemiring A] [Algebra K A]

/-- Idempotent device above the unit. On these devices, product is a join. -/
structure Stock (D : Device S A) : Prop where
  base : Le P (pure 1) D
  clone : Le P (D.prod D) D

variable {P} {D E F : Device S A}

lemma Stock.same (h : Stock P D) (e : Same P D E) : Stock P E :=
  ⟨h.base.trans e.le, (e.ge.prod e.ge).trans (h.clone.trans e.le)⟩

lemma stock_one : Stock P (pure (1:A)) :=
  ⟨.refl _,(prod_one ..).le⟩

lemma Stock.fst (h : Stock P E) (D : Device S A) : Le P D (D.prod E) :=
  (prod_one ..).ge.trans (h.base.prod_right D)

lemma Stock.snd (h : Stock P D) (E : Device S A) : Le P E (D.prod E) :=
  (one_prod ..).ge.trans (h.base.prod_left E)

lemma Stock.sup (h : Stock P F) (h₁ : Le P D F) (h₂ : Le P E F) : Le P (D.prod E) F :=
  (h₁.prod h₂).trans h.clone

lemma prod_prod (D E F G : Device S A) :
    Same P ((D.prod E).prod (F.prod G)) ((D.prod F).prod (E.prod G)) := by
  refine same_equiv (.prodProdProdComm ..) ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  · intro; exact mul_mul_mul_comm ..
  · intro; exact add_add_add_comm ..


lemma Stock.prod (h : Stock P D) (i : Stock P E) : Stock P (D.prod E) :=
  ⟨h.base.trans (i.fst D), (prod_prod ..).le.trans (h.clone.prod i.clone)⟩

section Map

variable [CommSemiring B] [Algebra K B]
variable {H : Type*} [FunLike H A B] [AlgHomClass H K A B]

lemma map_one_device (f : H) : Same P ((pure 1).map f) (pure 1) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one f) (fun _ => rfl)

lemma map_prod_device (D E : Device S A) (f : H) :
    Same P ((D.prod E).map f) ((D.map f).prod (E.map f)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_mul f ..) (fun _ => rfl)

lemma map_pi_device {I : Type} [Fintype I] (D : I → Device S A) (f : H) :
    Same P ((pi D).map f) (pi (fun i => (D i).map f)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_prod f ..) (fun _ => rfl)

lemma Stock.map (h : Stock P D) (f : H) : Stock P (D.map f) :=
  ⟨(map_one_device f).ge.trans (h.base.map f),
   (map_prod_device ..).ge.trans (h.clone.map f)⟩

end Map


variable {I : Type} [Fintype I]

lemma pi_empty [IsEmpty I] (D : I → Device S A) :
    Same P (pi D) (pure 1) := by
  refine same_equiv (Equiv.ofUnique _ _) (fun _ _ _ _ => ?_) ?_ ?_
  · trivial
  · simp
  · simp

lemma pi_split (D : I → Device S A) (i : I) :
    Same P (pi D) ((D i).prod (pi fun j : {j // j ≠ i} => D j)) :=
  same_equiv (.piSplitAt i _)
    (fun _ _ _ h => ⟨h i,fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)

lemma pi_closed (M : Device S A → Prop)
    (congr : ∀ D E, Same P D E → M E → M D)
    (base : M (pure 1))
    (mul : ∀ D E, M D → M E → M (D.prod E))
    {I : Type} [Fintype I] {D : I → Device S A} (h : ∀ i, M (D i)) :
    M (pi D) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact congr _ _ (pi_empty D) base
  | inr hI =>
    obtain ⟨i⟩ := hI
    refine congr _ _ (pi_split D i) (mul _ _ (h i) ?_)
    exact pi_closed M congr base mul (fun _ => h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)


lemma stock_pi {D : I → Device S A} (h : ∀ i, Stock P (D i)) : Stock P (pi D) :=
  pi_closed (Stock P) (P:=P) (fun _ _ e hh => hh.same e.symm) stock_one (fun _ _ => Stock.prod) h

lemma le_pi {D : I → Device S A} (h : ∀ i, Stock P (D i)) (i : I) : Le P (D i) (pi D) :=
  ((stock_pi (fun j : {j // j ≠ i} => h j)).fst _).trans (pi_split D i).ge

lemma Stock.pi_le (he : Stock P E) {D : I → Device S A} (h : ∀ i, Le P (D i) E) : Le P (pi D) E :=
  pi_closed (fun d => Le P d E) (P:=P) (fun _ _ e hh => e.le.trans hh) he.base
    (fun _ _ => he.sup) h

lemma pi_le_pi {I : Type} [Fintype I] {D E : I → Device S A} (h : ∀ i, Le P (D i) (E i)) :
    Le P (pi D) (pi E) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact (pi_empty D).le.trans (pi_empty E).ge
  | inr hI =>
    obtain ⟨i⟩ := hI
    refine (pi_split D i).le.trans (Le.trans ((h i).prod ?_) (pi_split E i).ge)
    exact pi_le_pi (fun _ => h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)

lemma same_pi {D E : I → Device S A} (h : ∀ i, Same P (D i) (E i)) :
    Same P (pi D) (pi E) :=
  (pi_le_pi (fun i => (h i).le)).antisymm (pi_le_pi (fun i => (h i).ge))

end Device
