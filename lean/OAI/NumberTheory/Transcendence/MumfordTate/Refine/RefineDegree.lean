module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Punch
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.SupportLift
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Refining in one degree

To replace all vertices of a given degree by covers:

1. Lift the cell to its support.
2. Refine covers there to compatible ones.
3. Form compatible Cartesian cubes of large dimension.
4. Substitute punctured cubes in the cell.

We axiomatize the requisite descent bound as `CubeBound`.
The replacement cell may have other vertices of the given degree,
but those are merely copies of old vertices from lower degrees.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)
namespace OAI.NumberTheory.Transcendence.Refine
open Cube Cell

variable {S : Scheme.{0}}

lemma BettiIsoThrough.comp {n : ℤ} {X Y Z : Cell (SFT S)} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : BettiIsoThrough n f) (hg : BettiIsoThrough n g) :
    BettiIsoThrough n (f ≫ g) := by
  intro s A _ i hi
  rw [pullHB, pull_comp, Cx.comp_H]
  exact (hf s A i hi).comp (hg s A i hi)

lemma BettiIsoThrough.ofIso (n : ℤ) {X Y : Cell (SFT S)} (f : X ⟶ Y) [IsIso f] :
    BettiIsoThrough n f :=
  fun _ _ _ _ _ ↦ Cx.iso_qiso (pullIso _ (asIso f)) _

def CubeBound (P : MorphismProperty (SFT S)) : Prop :=
  ∀ {ι : Type} [LinearOrder ι] [Fintype ι]
    (X : Cube ι ⥤ SFT S), IsCartesian X → (∀ i, P (leg X i)) →
    ∀ (s : S.pt ℂ) (A : Type) [AddCommGroup A], ∀ n < (Fintype.card ι : ℤ),
      Subsingleton ((cell X).HB s A n)

lemma bddBelow_deg {C : Type*} [Category* C] (A : Cell C) :
    ∃ d, ∀ i, d ≤ A.deg i := by
  obtain ⟨d,hd⟩ := (Set.finite_range A.deg).bddBelow
  exact ⟨d,fun i ↦ hd ⟨i,rfl⟩⟩

attribute [local implicit_reducible] suppIncl
variable {P : MorphismProperty (SFT S)} [P.IsStableUnderBaseChange] [P.IsMultiplicative]

lemma refine_degree [PunchIso.{0,0,0,1,0}]
    (bound : CubeBound P) (n b : ℤ) (X : Cell (SFT S))
    {Y : X.ι → SFT S} (f : ∀ i, Y i ⟶ X.X i)
    (hc : ∀ i, P (f i)) (ht : ∀ i, X.deg i < b → IsIso (f i)) :
    ∃ (Z : Cell (SFT S)) (g : Z ⟶ X), BettiIsoThrough n g ∧
      ∀ j, ∃ i, X.deg i ≤ Z.deg j ∧
        (X.deg i < b → Nonempty (Z.X j ≅ X.X i)) ∧
        (X.deg i = b → Z.deg j = b → ∃ e : Z.X j ≅ Y i, g.Row j i (of (e.hom ≫ f i))) := by
  obtain ⟨d,hd⟩ := bddBelow_deg X
  let ι := Fin (n+2-d).toNat
  let p (i : X.Supp) : Y i.idx ⟶ X.suppIncl.obj i := f i.idx
  let F := cubify ι p
  let A := X.suppCell
  let t := centerIso ι p
  refine ⟨punch F A, punchAug F A ≫ A.mapTrans t.hom ≫ X.suppIso.hom,
    .comp ?_ (.ofIso _ _), ?_⟩
  · intro s R _ m hm
    refine PunchIso.bijective F A _ m (fun i k hk ↦ ?_)
    refine bound (vertex F (A.X i)) (cartesian_cubify ι p _)
      (leg_property ι p P _ (fun j _ ↦ hc j.idx)) s R k ?_
    have : d ≤ A.deg i := hd i
    simp only [ι,Fintype.card_fin]
    omega
  · rintro ⟨i,a⟩
    let x : X.Supp := A.X i
    refine ⟨i,le_punch_deg F A (i,a), ?_, ?_⟩
    · intro hi
      exact vertex_isIso ι p x (fun j g ↦ ht j.idx ((Supp.Hom.path g).deg_le.trans_lt hi)) _
    · intro hi ha
      obtain ⟨k,rfl⟩ := eq_singletonP F A i a (le_of_eq (ha.trans hi.symm))
      have : IsIso (fromOne ι p x k) :=
        fromOne_property ι p (MorphismProperty.isomorphisms _) x
          (fun j g ne ↦ ht j.idx ((Supp.deg_lt g ne).trans_eq hi)) k
      refine ⟨asIso (fromOne ι p x k),?_⟩
      have row := (punchAug_row F A i k).comp
        ((A.mapTrans_spot t.hom i).toRow.comp (X.suppIso_hom_spot i).toRow)
      erw [ZArrow.comp_id (of (t.hom.app (A.X i))), ZArrow.of_comp_of] at row
      rw [asIso_hom]
      convert row using 1
      exact congrArg of (fromOne_comm ι p x k)

end OAI.NumberTheory.Transcendence.Refine
