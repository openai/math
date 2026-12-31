module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckVia
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentationSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Presenting a cover by restricting the deck group
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory
variable {k : Type} [CommRing k] {D : Display k}
  {S G H : Type} [Group G] [Group H]



namespace Sheet

/-- The presentation by tests with a section, i.e. a locally constant choice of sheet. -/
abbrev slices (P : Sheet D S) : Presentation D where
  val X := ULift.{1} {s : X.base.space → S // IsLocallyConstant s}
  map f v := ⟨fun x => P.trans f x (v.down.val (locMap f x)),
      ((locallyDiscrete (P.trans f).continuous).prodMk
        (v.down.property.comp_continuous (locMap f).continuous)).comp
      (fun p => p.1 p.2)⟩
  map_id _ := ULift.ext _ _ (Subtype.ext (by simp))
  map_comp _ _ _ := ULift.ext _ _ (Subtype.ext (by simp))
  rel _ := Eq
  equiv _ := eq_equivalence
  stable _ := by rintro _ _ rfl; rfl

theorem slices_matches (P : Sheet D S) {X Y : D.Test} (f : X ⟶ Y) (v w) :
    P.slices.Matches f v w ↔
      ∀ x, v.down.val x = P.trans f x (w.down.val (locMap f x)) := by
  constructor
  · rintro (e : v = P.slices.map f w)
    rw [e]
    intro; rfl
  exact fun h => ULift.ext _ _ (Subtype.ext (funext h))

end Sheet

namespace Deck

/-- Projection for a subgroup quotient. -/
abbrev preForgets (d : Deck D G) (i : H →* G) : DisplayMap (d.pre i).quot d.quot where
  data X := X.data
  map' f := f.arr
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

/-- Action transitive with stabilizer the given subgroup, and given cover
has transport by this action on tags. -/
structure TagLeaf (d : Deck D G) (P : Sheet d.quot S)
    (act : G →* Shuffle S) (s : S) (i : H →* G) : Prop where
  injective : Function.Injective i
  stab g : act g s = s ↔ g ∈ Set.range i
  transitive t : ∃ g, act g s = t
  trans {X Y : d.quot.Test} (f : X ⟶ Y) (x) :
    P.trans f x = act ((d.tag f)⁻¹)

namespace TagLeaf

variable {d : Deck D G} {P : Sheet d.quot S}
    {act : G →* Shuffle S} {s : S} {i : H →* G} (l : d.TagLeaf P act s i)

abbrev toSlices (l : d.TagLeaf P act s i) :
    DisplayMap (d.pre i).quot P.slices.site :=
  P.slices.lift (d.preForgets i)
    (fun _ => ⟨fun _ => s, .const _⟩) (by
      intro X Y f
      refine (P.slices_matches ..).mpr fun x => ?_
      rw [l.trans]
      exact ((l.stab _).mpr ⟨f.tag⁻¹, by
        rw [map_inv, ← f.eq]; rfl⟩).symm)


/-- Under these hypotheses the subgroup quotient is a presentation of the cover,
by the given sheet as choice of section. -/
theorem dense [IsPrest D] : IsDense l.toSlices where
  faithful f g e := by
    have e' : f.arr = g.arr := congrArg P.slices.proj.map e
    have : f = g := Via.ext e' (l.injective (by rw [← f.eq, ← g.eq, e']))
    subst g
    exact Locally.all fun _ _ => rfl
  full {X Y} f := by
    rcases isEmpty_or_nonempty X.base.space with h|h
    · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp h
      exact Locally.of_empty
    obtain ⟨x⟩ := h
    let f' := P.slices.proj.map f
    have e := (P.slices_matches ..).mp (P.slices.proj_matches f) x
    rw [l.trans] at e
    obtain ⟨t,ht⟩ := (l.stab (d.tag f')⁻¹).mp e.symm
    let g : X ⟶ Y := ⟨f',t⁻¹, by rw [map_inv,ht,inv_inv]; rfl⟩
    have eh : l.toSlices.map g = f := P.slices.hom_ext rfl
    exact Locally.all fun _ h => ⟨h ≫ g, by rw [l.toSlices.map_comp, eh]⟩
  cover X := by
    let v : X.base.space → S := (P.slices.label X).down.val
    have vc : IsLocallyConstant v := (P.slices.label X).down.property
    refine (locally_const vc).mono ?_
    rintro Y f ⟨t,ht⟩
    obtain ⟨g,hg⟩ := l.transitive (act ((d.tag (P.slices.proj.map f))⁻¹) t)
    let Z := d.up (P.slices.proj.obj Y)
    let Z' := (d.pre i).incl.obj (d.move g⁻¹ |>.obj Z)
    let j : Y ⟶ l.toSlices.obj Z' := P.slices.arr (d.shift g⁻¹ Z) (by
      refine (P.slices_matches ..).mpr fun y => ?_
      erw [l.trans]
      change _ = act ((d.tag (d.shift g⁻¹ Z))⁻¹) s
      rw [tag_shift, inv_inv]
      have e := (P.slices_matches ..).mp (P.slices.proj_matches f) y
      rw [locMap_map,l.trans] at e
      exact e.trans ((congrArg _ (ht y)).trans hg.symm))
    have : IsIso j := by
      apply Cartesian.isIso
      · exact IsPrest.cartesian _
      change IsIso (baseMap (d.shift _ _))
      rw [base_shift]
      exact inferInstanceAs (IsIso (𝟙 Z.base))
    exact ⟨_, j, inv j ≫ f, by simp⟩

end TagLeaf
end Deck
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

