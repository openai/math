module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack
public import OAI.NumberTheory.Langlands.LatticeModifications.Weaver
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
public import OAI.NumberTheory.Langlands.LatticeModifications.MicroLens
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRegister

/-!
# Permanent leaf and chip stacks

`brocade` determines the physical labels of every sigil. It is
independent of all chip placements, geometry and even zoom (a particular
stack uses zooms to select sigils). Its reservation pattern specifies
where workers are present.

General API for tensoring payloads over a finset: `tuck`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab
variable {K : LabelKit}

namespace Weaver

variable {D : Lab K → Type*} (G : Weaver D) {α : Type} {f : α → Lab K}
  (x : ∀ i, D (f i))

/-- Tensor over a word, on a stack. -/
def tuck (A : Finset α) : D (stack f A) :=
  G.weave (Parts.pack (branch f A)) (fun i => x i)

lemma tile_tuck {I : Type*} (A : Finset α) (g : I → stack f A) :
    G.tile g (G.tuck x A) =
      ∏ i : A, G.tile (fun t => stack.get f (g t) i i.2) (x i) :=
  G.tile_weave _ _ _

lemma tuck_congr (y : ∀ i, D (f i)) (A : Finset α) (h : ∀ i ∈ A, x i = y i) :
    G.tuck x A = G.tuck y A := congrArg _ (funext fun i : A => h i i.2)


lemma tuck_empty : G.tuck x ∅ = G.act (stack.unit f) G.unit := by
  apply tile_id_eq.mp
  rw [tile_tuck,tile_act]
  simp
  rfl

lemma tuck_single (i : α) :
    G.tuck x {i} = G.act (stack.single f i).symm (x i) := by
  apply tile_id_eq.mp
  rw [tile_tuck,tile_act]
  rw [Finset.prod_eq_single_of_mem (⟨i,Finset.mem_singleton_self i⟩) (Finset.mem_univ _)]
  · rfl
  · rintro ⟨j,hj⟩ _
    obtain rfl := Finset.mem_singleton.mp hj
    exact fun h => (h rfl).elim

variable [DecidableEq α]

private lemma cat_prod {M : Type*} [CommMonoid M] {A B C : Finset α}
    (h : CatWords A B C) (g : C → M) :
    (∏ i, g i) = (∏ i : A, g ⟨i,h.left i.2⟩) * ∏ i : B, g ⟨i,h.right i.2⟩ := by
  let f i := if hi : i ∈ C then g ⟨i,hi⟩ else 1
  have aux (D : Finset α) (h : D ⊆ C) : (∏ i : D, g ⟨i,h i.2⟩) = ∏ i ∈ D, f i := by
    rw [← Finset.prod_attach D f]
    apply Finset.prod_congr (by ext; simp)
    intro i _
    simp [f,h i.2]
  rw [aux A h.left,aux B h.right, ← Finset.prod_union h.disj]
  exact (aux C (by rfl)).trans (Finset.prod_congr h.eq.symm (by simp))

lemma tuck_merge {A B C : Finset α} (h : CatWords A B C) :
    G.act (stack.merge f h) (G.mul (G.tuck x A) (G.tuck x B)) = G.tuck x C := by
  apply tile_injective (stack.merge f h).surjective
  rw [tile_act,tile_mulPayload,tile_tuck,tile_tuck,tile_tuck]
  simp only [Gate.symm_apply_apply]
  symm
  rw [cat_prod h]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    congr 1
    exact funext fun t => stack.get_merge_left f h t i.2
  · apply Finset.prod_congr rfl
    intro i _
    congr 1
    exact funext fun t => stack.get_merge_right f h t i.2

end Weaver

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  (h : Chassis c) (R : RateAtlas K)

namespace Chassis

abbrev keptLab (x : Chip) (m : Micro) (t : TrimBits) : Lab K :=
  stack (h.leafLab R x m) (t.leaves m)

/-- Sigil label. -/
abbrev brocade (x : Badge → Chip) (m : Badge × ℕ → Micro)
    (P : Reserve) (i : Badge × ℕ) : Lab K :=
  h.keptLab R (x i.1) (m i) (P.bits i.1)

abbrev cloth (x : Badge → Chip) (m : Badge × ℕ → Micro)
    (P : Reserve) (A : Finset (Badge × ℕ)) : Lab K :=
  stack (h.brocade R x m P) A

end Chassis

end OAI.NumberTheory.Langlands.LatticeModifications
