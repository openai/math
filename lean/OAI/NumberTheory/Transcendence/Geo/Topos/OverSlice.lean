module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower
public import OAI.NumberTheory.Transcendence.Geo.Topos.SliceBasic

/-!
# Slices of point-tested sites

For a morphism which itself is a chart, the tautological section
exhibits the source site as a slice (criterion `IsSlice`). More
generally a morphism which is locally in `P` automatically satisfies
the refinement condition; it remains only to check bijectivity on
total points.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Function

namespace OAI.NumberTheory.Transcendence.OverSite

open Sh OverPoint

universe u

variable {C : Type u} [Category.{0} C] [HasPullbacks C]
  {P : MorphismProperty C}
  [P.IsMultiplicative] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
  {ι : Type u} {Z : ι → C}
  {X Y : C} {f : X ⟶ Y}

variable (Z)

theorem bijective_total_squarePiece
    {U : OverChart P Y} {V : OverChart P X} {b : V.left ⟶ U.left}
    (w : CommSq b V.hom U.hom f)
    (hb : Bijective fun p : OverPoint Z V.left => p.push b) :
    Bijective (squarePiece Z w).total := by
  apply ((Lift.sigmaEquiv U.hom).bijective.of_comp_iff' _).mp
  exact hb.comp (Lift.sigmaEquiv V.hom).bijective

theorem bijective_total_squarePiece_of_iso
    {U : OverChart P Y} {V : OverChart P X} {b : V.left ⟶ U.left} [IsIso b]
    (w : CommSq b V.hom U.hom f) :
    Bijective (squarePiece Z w).total :=
  bijective_total_squarePiece Z w (bijective_iff_has_inverse.mpr
    ⟨fun p => p.push (inv b),
     fun p => by simp only [← push_comp, IsIso.hom_inv_id, push_id],
     fun p => by simp only [← push_comp, IsIso.inv_hom_id, push_id]⟩)

variable {Z}

theorem isSlice_of_local
    {A : Sh (OverSite P Z Y)} {B : Sh (OverSite P Z X)}
    {k : Piece (map P Z f) A B}
    (hb : Bijective k.total)
    (hl : ∀ p, B p → ∃ W : OverChart P X,
      P (W.hom ≫ f) ∧ Nonempty (Lift p W.hom)) :
    k.IsSlice where
  bijective := hb
  refine U _ J m a _ p j := by
    obtain ⟨W₀, h₀, ⟨w₀⟩⟩ := hl p (m p j)
    obtain ⟨V, v, i, r, rfl, _⟩ := (OverSite P Z X).refine_pair j w₀
    obtain ⟨W, i', w, b, sq, rfl, h⟩ :=
      refine_piece (a.pre ((OverSite P Z X).yonMap i)) v
    let T : OverChart P Y :=
      ⟨W.left, W.hom ≫ f, by
        rw [← (i' ≫ r).w, Category.assoc]
        exact P.comp_mem _ _ (i' ≫ r).prop h₀⟩
    let g : T ⟶ U := ⟨b, sq.w⟩
    have w' : CommSq (𝟙 _) W.hom T.hom f := ⟨Category.id_comp _⟩
    exact ⟨T, W, (OverSite P Z Y).yonMap g,
      ((OverSite P Z X).yonMap i).comp ((OverSite P Z X).yonMap i'),
      squarePiece Z w', w, bijective_total_squarePiece_of_iso Z w', rfl,
      fun q z => (h q z).trans <| Lift.ext <|
        show z.hom ≫ b = (z.hom ≫ 𝟙 _) ≫ b by rw [Category.comp_id]⟩

theorem isSlice
    {A : Sh (OverSite P Z Y)} {B : Sh (OverSite P Z X)}
    {k : Piece (map P Z f) A B}
    (hf : P f) (hb : Bijective k.total) : k.IsSlice :=
  isSlice_of_local hb fun p _ => ⟨OverChart.unit P X,
    P.comp_mem _ _ (P.id_mem _) hf, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩

variable (Z)

theorem isSlice_squarePiece_of_iso
    {U : OverChart P Y} {V : OverChart P X} {b : V.left ⟶ U.left} [IsIso b]
    (w : CommSq b V.hom U.hom f) :
    (squarePiece Z w).IsSlice :=
  isSlice_of_local (bijective_total_squarePiece_of_iso Z w) fun _ x =>
    ⟨V, w.w ▸ P.comp_mem _ _ (P.of_isIso b) U.prop, ⟨x⟩⟩

/-- The tautological piece exhibits the site of a chart as slice. -/
def tautPiece (U : OverChart P Y) :
    Piece (map P Z U.hom) ((OverSite P Z Y).yon U)
      (Sh.const (OverSite P Z U.left) Unit) :=
  .chart (taut Z U)

@[simp] theorem tautPiece_app (U : OverChart P Y) (p : OverPoint Z U.left) :
    (tautPiece Z U).app p () = p.taut U.hom := rfl

theorem isSlice_tautPiece (U : OverChart P Y) : (tautPiece Z U).IsSlice := by
  apply isSlice U.prop
  apply ((Lift.sigmaEquiv U.hom).bijective.of_comp_iff' _).mp
  exact bijective_iff_has_inverse.mpr ⟨fun p => ⟨p, ()⟩, fun _ => rfl, fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.OverSite
