module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.DG.KillSpec.KillTest
public import OAI.NumberTheory.Langlands.Probe.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Raise

/-!
# Resolving complexes into a tail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open DG _root_.CategoryTheory LatticeModifications

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (d : ι → ℕ)

namespace Koszul
variable (i : ι) {h : G} (hh : 0 ≤ h)
set_option backward.isDefEq.respectTransparency false in

/-- Cube translating whole line category at once. -/
def shiftCube : Cube.Vtx (d i + 1) ⥤ (Line G d ⥤ Line G d) where
  obj s := (Affine.translate (axis i (∑ j, weight d i h s j))).line d
  map {s t} f := {
    app x := (koszul d x.level i hh).map f
    naturality {x y} g := by
      induction g using Line.induction with
      | zero => rw [Functor.map_zero,Functor.map_zero,Limits.zero_comp,Limits.comp_zero]
      | add _ _ ih ik => rw [Functor.map_add,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add,ih,ik]
      | smul _ _ ih => rw [Functor.map_smul,Functor.map_smul,Linear.smul_comp,Linear.comp_smul,ih]
      | edge m =>
        rw [Affine.line_edge, Affine.line_edge, koszul_map, koszul_map,
          ← Monom.edge_comp, ← Monom.edge_comp]
        congr 1
        ext k j
        obtain rfl | hk := eq_or_ne k i
        · simp [add_comm]
        · simp [hk] }
  map_id _ := NatTrans.ext (funext fun _ => (koszul ..).map_id _)
  map_comp f g := NatTrans.ext (funext fun _ => (koszul ..).map_comp f g)

instance (s) : ((shiftCube d i hh).obj s).Additive :=
  inferInstanceAs (((Affine.translate _).line d).Additive)

lemma shiftCube_bot : (shiftCube d i hh).obj ⊥ = 𝟭 _ := by
  simp [shiftCube, weight, Affine.line_translate_zero]


lemma shiftCube_le {s} (hs : s ≠ ⊥) (x : Line G d) :
    x.level + axis i h ≤ Line.level (((shiftCube d i hh).obj s).obj x) := by
  change _ ≤ x.level + axis i (∑ j, weight d i h s j)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
  have jh : weight d i h s j = h := by simp [weight]; cases hj' : s j <;> simp_all
  have k : h ≤ ∑ l, weight d i h s l := by
    refine (le_of_eq jh.symm).trans (Finset.single_le_sum (f := weight d i h s)
      (fun k _ => ?_) (Finset.mem_univ j))
    unfold weight
    split <;> simp [hh]
  intro l
  simp only [Pi.add_apply,add_le_add_iff_left]
  obtain rfl | a := eq_or_ne l i
  · simpa
  · simp [a]

end Koszul

open Koszul

set_option backward.isDefEq.lazyProjDelta false in
lemma resolvesOn_tail [Finite ι] [RoofLaw] (a : ι → G) :
    (spec G d).test.ResolvesOn (fun x => a ≤ Line.level x) := by
  classical
  let := Fintype.ofFinite ι
  let p (s : Finset ι) (x : Line G d) := ∀ i ∈ s, a i ≤ x.level i
  have key (s) : (spec G d).test.ResolvesOn (p s) := by
    induction s using Finset.induction_on with
    | empty => exact fun X => Test.Reach.refl (by simp [cpx.Cover,p])
    | @insert i s hn ih =>
      intro X
      refine Test.Reach.trans (ih X) (fun Y hY => ?_)
      obtain ⟨v,hv⟩ := (Set.finite_range fun j => a i - Line.level (Y.cell j) i).bddAbove
      let h := max 0 v

      have hh : 0 ≤ h := le_max_left ..
      have changeObj (F : Line G d ⥤ Line G d) [F.Additive] (e : F = 𝟭 _) :
          (cpx.map F).obj Y = Y := by subst F; rfl
      rw [← changeObj _ (shiftCube_bot d i hh)]
      refine Test.reach_of_cube (S := (spec G d).test) (C := Line G d) Y (shiftCube d i hh)
        (fun j => Test.null_of_rel _ ⟨Line.level (Y.cell j),i,h,hh,rfl⟩) ?_
      intro u hu j k hk
      refine le_trans ?_ (shiftCube_le d i hh hu _ k)
      obtain rfl|hk' := eq_or_ne k i
      · simp only [Pi.add_apply, axis_here]
        exact sub_le_iff_le_add'.mp (le_trans (hv ⟨j,rfl⟩) (le_max_right ..))
      · simpa [hk'] using hY j k (by simpa [hk'] using hk)
  have e : p Finset.univ = fun x => a ≤ Line.level x := by
    funext x
    simp [p,Pi.le_def]
  exact e ▸ key Finset.univ

lemma resolvesOn [Finite ι] [RoofLaw] (p : Line G d → Prop)
    (hp : ∃ a, ∀ x, a ≤ Line.level x → p x) :
    (spec G d).test.ResolvesOn p := by
  obtain ⟨a,h⟩ := hp
  intro X
  obtain ⟨Y,cover,f,g⟩ := resolvesOn_tail d a X
  exact ⟨Y,fun i => h _ (cover i),f,g⟩

end OAI.NumberTheory.Langlands.Probe
