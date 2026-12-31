module

public import OAI.NumberTheory.Langlands.Recording.Wire

/-!
# Tiling wires and flattening
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac


variable {C : Ac} [Abel C]
  {I J K S : Type*} [Finite I] [Finite J] [Finite K] [Finite S]
  {X : S → C}

theorem wire_inv_tuple (g : S → Perm J) (x : J → ∀ s, El (X s)) :
    (wire X g).inv (tuple fun j => tuple (x j)) =
      tuple (fun j => tuple fun s => x (g s j) s) :=
  el_ext fun _ => el_ext fun _ => by simp

variable [Measured C] [LengthComplete C]

theorem tile_wire (A : Score (Sb (copies I (bipro X))))
    (g : S → Perm I) (g' : S → Perm J) (e : J ≃ K × I)
    (he : ∀ s k i, g' s (e.symm (k,i)) = e.symm (k, g s i)) :
    ((wire X g).score A).tile e = (wire X g').score (A.tile e) := by
  apply Score.ext; funext t
  simp only [Score.ge_tile, IsoA.ge_score]
  apply Sb.ext_tuple₂
  intro x
  simp only [Sb.mem_tile, IsoA.mem_sub, wire_inv_tuple]
  apply forall_congr'
  intro k
  have : (fun i => tuple fun s => x (g' s (e.symm (k, i))) s) =
      (fun i => tuple fun s => x (e.symm (k, g s i)) s) := by
    funext i
    exact congrArg tuple (funext fun s => by rw [he])
  rw [this]

theorem diag_tile {V : C} (F : Score (Sb V)) (e : J ≃ K × I) :
    F.diag J = (F.diag I).tile e := by
  apply Score.ext; funext t
  simp only [Score.ge_tile, Score.ge_diag]
  apply Sb.ext_tuple
  intro x
  simp only [Sb.mem_tile, Sb.tuple_mem_prodPi]
  exact ⟨fun h _ _ => h _, fun h j => by simpa using h (e j).1 (e j).2⟩

theorem wire_const_diag (F : Score (Sb (bipro X))) (π : Perm I) :
    (wire X (fun _ => π)).score (F.diag I) = F.diag I := by
  apply Score.ext; funext t
  simp only [IsoA.ge_score, Score.ge_diag]
  apply Sb.ext_tuple₂
  intro x
  simp only [IsoA.mem_sub, wire_inv_tuple, Sb.tuple_mem_prodPi]
  exact ⟨fun h i => by simpa using h (π.symm i), fun h _ => h _⟩

omit [Finite S] [Finite J] in
/-- Flatten wire as permutation on repeat × sector. -/
def wirePerm (g : S → Perm J) : Perm (J × S) where
  toFun x := (g x.2 x.1,x.2)
  invFun x := ((g x.2).symm x.1,x.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

theorem pack_wire {E : C} (g : S → Perm J)
    (A : Score (Sb (copies J (copies S E)))) :
    let e := copies.packProd E (Equiv.refl (J × S))
    e.score ((wire (fun _ => E) g).score A) =
      (e.score A).reindex (wirePerm g) := by
  apply Score.ext; funext t
  simp only [Score.ge_reindex, IsoA.ge_score]
  apply Sb.ext_tuple
  intro x
  simp only [Sb.mem_reindex, IsoA.mem_sub, copies.packProd_inv_tuple, wire_inv_tuple]
  rfl

theorem pack_diag {E : C} (F : Score (Sb (copies S E))) :
    (copies.packProd E (Equiv.refl (J × S))).score (F.diag J) =
      F.replicate J :=
  Score.ext (funext fun _ => rfl)

end OAI.NumberTheory.Langlands.Recording
