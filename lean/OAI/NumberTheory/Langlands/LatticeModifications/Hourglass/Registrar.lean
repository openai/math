module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
## Reading gaps from ranks

For the top of the hourglass: if two readings of an additive category have the same
ranks on all maps (e.g. ranks in all rectangular presentations have been compared
directly), then they detect the same bottlenecks also in differentials assembled
from finite arrays of maps of this category. No requirement for the differentials
to square to zero.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

namespace Registrar
variable {C D : Ac} [Abel D] [Measured D] (F : AF C D)

open bipro (matrix)
open Mor
open scoped Ac

def gap {X Y Z : D} (f : Mor X Y) (g : Mor Y Z) :=
  (len D).rk (f ≫ₐ g) + len D Y - ((len D).rk f + (len D).rk g)

theorem criterion {X Y Z : D} (f : Mor X Y) (g : Mor Y Z) :
    g.ker ≤ f.range ↔ gap f g = 0 := by
  rw [gap, sub_eq_zero, eq_comm]
  rw [← (len D).rk_seq_add f g, ← (len D).ker_add_rk g, ← add_assoc, add_left_inj, add_right_inj]
  exact ⟨fun h => by rw [inf_eq_right.2 h],
    fun h => inf_eq_right.1 ((len_faithful D).sb_eq inf_le_right h)⟩

private theorem from_eq {X Y X' Y' : D} {f : Mor X Y} {g : Mor X' Y'}
    {e : IsoA X X'} {e' : IsoA Y Y'} (w : f ≫ₐ e'.hom = e.hom ≫ₐ g) :
    (len D).rk f = (len D).rk g := by
  rw [← (len D).rk_seq_monic f e'.hom_monic, w, (len D).rk_epic_seq e.hom_epic]

variable {I J K : Type} [Finite I] [Finite J] [Finite K]
  {X : I → C} {Y : J → C} {Z : K → C}
  (f : ∀ j i, Mor (X i) (Y j)) (g : ∀ k j, Mor (Y j) (Z k))

theorem formula :
    gap (matrix fun j i => F.map (f j i)) (matrix fun k j => F.map (g k j)) =
      (len D).rk (F.map (matrix f ≫ₐ matrix g)) + (len D).rk (F.map (aid (bipro Y))) -
        ((len D).rk (F.map (matrix f)) + (len D).rk (F.map (matrix g))) := by
  have w : F.map (matrix f ≫ₐ matrix g) ≫ₐ (F.biproIso Z).hom = (F.biproIso X).hom ≫ₐ
      matrix (fun j i => F.map (f j i)) ≫ₐ matrix (fun k j => F.map (g k j)) := by
    rw [F.map_seq, seq_assoc, F.biproIso_matrix, ← seq_assoc, F.biproIso_matrix, seq_assoc]
  rw [gap, from_eq (F.biproIso_matrix f), from_eq (F.biproIso_matrix g), from_eq w,
    F.map_aid, Length.rk_aid, (len D).iso (F.biproIso Y)]
