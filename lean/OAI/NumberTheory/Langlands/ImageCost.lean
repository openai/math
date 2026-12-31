module

public import OAI.NumberTheory.Langlands.RepresentSylv
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import Mathlib.Basic.Real.Basic

/-!
# A criterion for Sylvester ranks

View the category through any family of additive functors into abelian categories.
Assign a cost to tuples of subobjects, satisfying an exchange inequality.
Then the cost of the image is a Sylvester rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {I : Type} {C : Ac} {D : I → Ac} [∀ i, Abel (D i)]
  (F : ∀ i, AF C (D i))

namespace ImageCost

abbrev Cut (X : C) := ∀ i, Sb (F i X)

variable {X Y Z : C}

def push (f : Mor X Y) (U : Cut F X) : Cut F Y :=
  fun i => ((F i).map f).push (U i)

def pull (f : Mor X Y) (V : Cut F Y) : Cut F X :=
  fun i => ((F i).map f).pull (V i)

def image (f : Mor X Y) : Cut F Y :=
  fun i => ((F i).map f).range

theorem push_id (U : Cut F X) : push F (aid X) U = U :=
  funext fun _ => by rw [push, AF.map_aid, Mor.aid_push]

theorem push_seq (f : Mor X Y) (g : Mor Y Z) (U : Cut F X) :
    push F (f ≫ₐ g) U = push F g (push F f U) := by
  funext i
  rw [push, AF.map_seq, Mor.seq_push]; rfl

theorem push_le (f : Mor X Y) (U : Cut F X) (V : Cut F Y) :
    push F f U ≤ V ↔ U ≤ pull F f V :=
  forall_congr' fun _ => Mor.push_le_iff

theorem image_zero : image F (0 : Mor X Y) = ⊥ := by
  funext i
  rw [image, AF.map_zero, Mor.range_zero]; rfl

theorem image_seq (f : Mor X Y) (g : Mor Y Z) :
    image F (f ≫ₐ g) = push F g (image F f) := by
  funext i
  rw [image, AF.map_seq, Mor.range_seq]; rfl

theorem image_seq_le (f : Mor X Y) (g : Mor Y Z) : image F (f ≫ₐ g) ≤ image F g := by
  rw [image_seq]
  exact fun _ => Mor.push_le_range _ _

theorem image_add (f g : Mor X Y) :
    image F (f + g) ≤ image F f ⊔ image F g := by
  intro i
  rw [image, AF.map_add]
  rintro _ ⟨x,rfl⟩
  rw [Mor.add_apply]
  exact ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

end ImageCost

open ImageCost in
structure ImageCost where
  cost : ∀ X : C, Cut F X → ℝ
  mono X : Monotone (cost X)
  bot X : cost X ⊥ = 0
  exchange {X Y : C} (f : Mor X Y) (U V) :
    cost X (U ⊓ pull F f V) + cost Y (push F f U ⊔ V) ≤ cost X U + cost Y V

namespace ImageCost

variable {F} (c : ImageCost F) {X Y Z : C}

def rank (f : Mor X Y) : ℝ := c.cost Y (image F f)

theorem nonneg (U : Cut F X) : 0 ≤ c.cost X U :=
  (c.bot X).symm.le.trans (c.mono X bot_le)

theorem cut (f : Mor X Y) (U) :
    c.cost X (U ⊓ pull F f ⊥) + c.cost Y (push F f U) ≤ c.cost X U := by
  simpa [c.bot] using c.exchange f U ⊥

theorem cost_push (f : Mor X Y) (U) : c.cost Y (push F f U) ≤ c.cost X U :=
  le_trans (le_add_of_nonneg_left (c.nonneg _)) (c.cut f U)

theorem cost_sup (U V : Cut F X) : c.cost X (U ⊔ V) ≤ c.cost X U + c.cost X V := by
  have h := c.exchange (aid X) U V
  rw [push_id] at h
  exact le_trans (le_add_of_nonneg_left (c.nonneg _)) h

theorem seq_left (f : Mor X Y) (g : Mor Y Z) : c.rank (f ≫ₐ g) ≤ c.rank f := by
  rw [rank, image_seq]
  exact c.cost_push _ _

theorem seq_right (f : Mor X Y) (g : Mor Y Z) : c.rank (f ≫ₐ g) ≤ c.rank g :=
  c.mono _ (image_seq_le F _ _)

theorem add (f g : Mor X Y) : c.rank (f+g) ≤ c.rank f + c.rank g :=
  le_trans (c.mono _ (image_add F f g)) (c.cost_sup _ _)

theorem cut_arrow (f : Mor X Y) (g : Mor Y Z) {W}
    (e : Mor W X) (h : (e ≫ₐ f) ≫ₐ g = 0) :
    c.rank (e ≫ₐ f) + c.rank (f ≫ₐ g) ≤ c.rank f := by
  refine le_trans ?_ (c.cut g (image F f))
  rw [← image_seq]
  exact add_le_add (c.mono Y (le_inf (image_seq_le F _ _)
    (by rw [← push_le, ← image_seq, h, image_zero]))) le_rfl

open bip

variable {X' Y' : C}

theorem block (f : Mor X Y) (g : Mor X' Y') (b : Mor (bip X X') (bip Y Y'))
    (hl : inl ≫ₐ b = f ≫ₐ inl) (hr : b ≫ₐ snd = snd ≫ₐ g) :
    c.rank f + c.rank g ≤ c.rank b := by
  refine le_trans ?_ (c.cut_arrow b snd inl (by simp [hl]))
  apply add_le_add
  · simpa [hl] using c.seq_left (inl ≫ₐ b) fst
  · simpa [hr] using c.seq_right inr (b ≫ₐ snd)

theorem isSylv : IsSylv c.rank where
  zero X Y := by rw [rank, image_zero, c.bot]
  seq_left := c.seq_left
  seq_right := c.seq_right
  diag f g := by
    refine le_antisymm ?_ (c.block f g _ (inl_map ..) (map_snd ..))
    rw [map, lift]
    exact (c.add _ _).trans <| add_le_add
      ((c.seq_left _ _).trans (c.seq_right _ _))
      ((c.seq_left _ _).trans (c.seq_right _ _))
  upper f t g := c.block f g _ (by simp [upper, Mor.seq_add]) (by simp [upper, Mor.add_seq])

end ImageCost
end OAI.NumberTheory.Langlands
