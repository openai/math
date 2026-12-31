module

public import OAI.Probability.Langlands.Amal.Alg.Pair
public import OAI.Probability.Langlands.Amal.Degree
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Slot algebra

`zip` places on even and odd slots respectively.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac

namespace Alg

open NumberTheory.Langlands

open Slots

variable {Λ κ κ' : Type} {A : Ac.{0}} {X X' X'' Y Y' Y'' : A}
local notation "S" => Slots Λ κ

theorem place_inner (a : κ → ℕ ↪ ℕ) (f : Arr S X X') :
    ∃ p : Sˣ, f ≫ₐ (shake p X').hom = (shake p X).hom ≫ₐ push (place a) f := by
  choose p hp using fun d => Slots.place_inner (Λ := Λ) d a
  open Filter in
  have hev : ∀ᶠ d in atTop, f ≫ₐ (shake (p d) X').hom =
      (shake (p d) X).hom ≫ₐ push (place a) f := by
    induction f using ind with
    | atom e b =>
      obtain ⟨d,hd⟩ := fits_some e
      filter_upwards [eventually_ge_atTop d] with d' hd'
      simp [hp d' e (hd.mono hd')]
    | add _ _ hf hg =>
      filter_upwards [hf, hg] with d hf hg
      rw [push_add, Mor.add_seq, Mor.seq_add, hf, hg]
  obtain ⟨d,h⟩ := hev.exists
  exact ⟨_,h⟩

variable [Tensor A]

def zip (f : Arr S X X') (g : Arr S Y Y') : Arr S (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  pair (push ev f) (push od g)

@[simp] theorem zip_atom (e d : S) (a : Mor X X') (b : Mor Y Y') :
    zip (atom e a) (atom d b) = atom (ev e * od d) (a ⊗ₐ b) := by simp [zip]

theorem add_zip (f f' : Arr S X X') (g : Arr S Y Y') :
    zip (f+f') g = zip f g + zip f' g := by simp [zip, add_pair]

theorem zip_add (f : Arr S X X') (g g' : Arr S Y Y') :
    zip f (g+g') = zip f g + zip f g' := by simp [zip, pair_add]

@[simp] theorem zip_aid :
    zip (aid (obj S X)) (aid (obj S Y)) = aid (obj S (X ⊗ₒ Y)) := by simp [zip]

theorem zip_seq (f : Arr S X X') (f' : Arr S X' X'') (g : Arr S Y Y') (g' : Arr S Y' Y'') :
    zip (f ≫ₐ f') (g ≫ₐ g') = zip f g ≫ₐ zip f' g' := by
  rw [zip, push_seq, push_seq]
  exact pair_inter ev od eo_comm _ _ _ _

theorem color_zip (i : κ ↪ κ') (f : Arr S X X') (g : Arr S Y Y') :
    push (color i) (zip f g) = zip (push (color i) f) (push (color i) g) := by
  have cm (a : ℕ ↪ ℕ) :
      (color (Λ := Λ) i).comp (place fun _ => a) = (place fun _ => a).comp (color i) :=
    MonoidHom.ext fun x => (place_color i (fun _ => a) x).symm
  unfold zip ev od
  rw [push_pair, push_push, push_push, cm, cm, push_push, push_push]

@[instance_reducible] def zipBi : BiAF (Alg S A) (Alg S A) (Alg S A) where
  obj U V := obj S (base U ⊗ₒ base V)
  map {U U' V V'} := zip (X := base U) (X' := base U') (Y := base V) (Y' := base V')
  map_aid U V := zip_aid (X := base U) (Y := base V)
  map_seq f f' g g' := zip_seq f f' g g'
  add_map f f' g := add_zip f f' g
  map_add f g g' := zip_add f g g'

theorem zipBi_map (f : Arr S X X') (g : Arr S Y Y') :
    zipBi.map f g = zip f g := rfl

end Alg

end OAI.Probability.Langlands.Amal
