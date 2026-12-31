module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers

/-!
# Earning cubes

Paying is invariant across meal isomorphisms preserving the recipe and
the cut, as are cubical tests compatible with them. We can also test
earnings by their images in the total.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube
open scoped Ac

variable {n : ℕ}

section

variable {C : Ac} [Abel C] {X Y : Vtx n → C}
  {f : ∀ s t, Edge s t → Mor (X s) (X t)}
  {g : ∀ s t, Edge s t → Mor (Y s) (Y t)}

lemma noGap_iff_range (i : ∀ v, Mor (X v) (Y v))
    (h : ∀ v, (i v).Monic)
    (sq : ∀ v t e, f v t e ≫ₐ i t = i v ≫ₐ g v t e)
    {S : ∀ v, Sb (Y v)} (r : ∀ v, (i v).range = S v) :
    NoGap X f ↔ ∀ k,
      demand Y g S (fun _ => ⊥) k ≤ supply Y g S (fun _ => ⊥) k := by
  refine forall_congr' fun k => Iff.symm ?_
  refine LayerTest.square_on (fun _ => True) (fun v _ => Sq.mono _ (h v))
    ?_ (fun s _ => (Sq.mono_hi _).trans (r s)) (fun s _ => Sq.mono_lo _) k (by simp)
  intro v t _ _ e x y hxy
  rw [Sq.mono_has] at *
  rw [← hxy, ← Mor.seq_apply, sq, Mor.seq_apply]


lemma noGap_iff_iso (i : ∀ v, Mor (X v) (Y v))
    (h : ∀ v, (i v).IsIso)
    (sq : ∀ v t e, f v t e ≫ₐ i t = i v ≫ₐ g v t e) :
    NoGap X f ↔ NoGap Y g :=
  noGap_iff_range i (fun v => (h v).iso.hom_monic) sq
    (fun v => Mor.epic_iff_range.mp (h v).iso.hom_epic)

end

namespace Wage

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {U : UFrame I} {p : Lamps M}
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {w : Wage U p Z}
variable [U.CI] {x x' : Vtx n → Qty} {b b' : Vtx n → ℚ} {B B' : Box M n}

lemma Honors.congr (h : w.Honors B x b)
    {i : ∀ v, Mor (meal U p (B.obj v)) (meal U p (B'.obj v))}
    (m : ∀ v, w.Match (x v) (b v) (x' v) (b' v) (i v))
    (sq : ∀ v t e,
      mealMap U p (B.edge v t e) ≫ₐ i t = i v ≫ₐ mealMap U p (B'.edge v t e)) :
    w.Honors B' x' b' := by
  have a v t e := (h.edges v t e).accord (m v).src (m t).src
  have a' v t e := (m v).accord_square (m t) (a v t e) (sq v t e)
  refine ⟨fun v t e => (a' v t e).paid, fun z =>
    (noGap_iff_iso _ (fun v => (m v).transfer_iso z) ?_).mp (h.clears z)⟩
  intro v t e

  exact ((a v t e).transfer_seq z (m t).accord).symm.trans <|
    (congrArg _ (sq v t e)).trans ((m v).accord.transfer_seq z (a' v t e))

lemma honors_iff
    {i : ∀ v, Mor (meal U p (B.obj v)) (meal U p (B'.obj v))}
    (m : ∀ v, w.Match (x v) (b v) (x' v) (b' v) (i v))
    (sq : ∀ v t e,
      mealMap U p (B.edge v t e) ≫ₐ i t = i v ≫ₐ mealMap U p (B'.edge v t e)) :
    w.Honors B x b ↔ w.Honors B' x' b' := by
  refine ⟨fun h => h.congr m sq, fun h => h.congr (fun v => (m v).inv) ?_⟩
  intro v t e
  have k := (m v).iso.iso.hom_seq_eq_iff.mp (sq v t e).symm
  rw [k, ← Mor.seq_assoc]
  exact ((m t).iso.iso.seq_hom_eq_iff.mp rfl).symm

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
