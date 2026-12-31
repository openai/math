module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentSheaf
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# The canonical torsor really presents the map from upstairs

Slice site of the quotient by the canonical torsor. The upstairs site maps into it,
equivalence in the sense of presentations. Discrete coefficients are the constant
sheaf in terms of local detection and surjectivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k}


section
variable (D) (M : Type) [TopologicalSpace M]

/-- Inclusion of constants. -/
def constBracket : (Functor.const D.Testᵒᵖ).obj (ULift.{1} M) ⟶ bracket D M where
  app _ := ↾fun m => ⟨.const _ m.down⟩
  naturality _ _ _ := rfl

/-- Discrete coefficients: the constant sheaf. -/
theorem sheafification_const [IsSite D] [DiscreteTopology M] :
    Presheaf.IsSheaf D.J (bracket D M) ∧
    IsIso ((presheafToSheaf D.J (Type 1)).map (constBracket D M)) := by
  refine ⟨isSheaf_bracket _ _, ?_⟩
  rw [← D.J.W_iff, D.J.W_iff_isLocallyBijective, isLocallyInjective_iff,
    isLocallySurjective_iff]
  constructor
  · intro X a b h
    rcases isEmpty_or_nonempty X.base.space with h|x
    · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp h
      exact Locally.of_empty
    · exact Locally.all fun _ _ =>
        ULift.ext _ _ (congrArg (fun v => v.down (Classical.choice x)) h)
  · intro X v
    change ULift C(X.base.space, M) at v
    refine (locally_const ((IsLocallyConstant.iff_continuous _).mpr
      v.down.continuous)).mono ?_
    rintro Y f ⟨m,h⟩
    exact ⟨⟨m⟩, ULift.ext _ _ (ContinuousMap.ext h).symm⟩
end

namespace Deck

variable [IsSite D] {G : Type} [Group G] [TopologicalSpace G]
  [DiscreteTopology G] (S : Deck D G)

/-- Presentation by sections of the canonical right torsor. -/
abbrev lifts := Presentation.ofPsh S.canonical.torsor.presheaf

theorem matches_lifts {X Y : S.quot.Test} (f : X ⟶ Y) (g h) :
    S.lifts.Matches f g h ↔
      ∀ x, g.down x = (S.tag f)⁻¹ * h.down (locMap f x) :=
  ⟨fun e x => congrArg (fun v => v.down x) (show g = S.lifts.map f h from e),
    fun e => ULift.ext _ _ (ContinuousMap.ext e)⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Comparison over the quotient from upstairs to lifts: tautological section. -/
abbrev toLifts : DisplayMap D S.lifts.site :=
  S.lifts.lift S.incl (fun _ => ⟨1⟩) (by simp [matches_lifts])

/-- The move by g upstairs matches right translation by g⁻¹ on the torsor section,
via the canonical arrow in the quotient. -/
theorem lifts_move (X : D.Test) (g : G) :
    ∃ f : S.lifts.test (S.incl.obj X) ⟨.const _ g⁻¹⟩ ⟶ S.toLifts.obj ((S.move g).obj X),
      S.lifts.proj.map f = S.shift g X ∧ IsIso f := by
  let v := S.shift g X
  refine ⟨S.lifts.arr v ?_, rfl, ?_⟩
  · exact (S.matches_lifts ..).mpr fun x =>
      ((mul_one _).trans (congrArg Inv.inv (S.tag_shift _ _))).symm
  · apply Cartesian.isIso
    · exact (S.lifts.cartesian_iff _).mpr (Cartesian.of_iso v)
    · change IsIso (baseMap (S.shift g X))
      rw [S.base_shift]
      exact inferInstanceAs (IsIso (𝟙 X.base))

set_option backward.isDefEq.respectTransparency.types false in
theorem liftsPresentation : IsDense S.toLifts where
  faithful f g e := by
    have e' : S.incl.map f = S.incl.map g := congrArg S.lifts.proj.map e
    cases S.incl_injective e'
    exact Locally.all fun _ _ => rfl
  full {X Y} f := by
    rcases isEmpty_or_nonempty X.base.space with h|h
    · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp h
      exact Locally.of_empty
    obtain ⟨x⟩ := h
    have e := (S.matches_lifts ..).mp (S.lifts.proj_matches f) x
    change 1 = _ * 1 at e
    have ht : S.tag (S.lifts.proj.map f) = 1 := by simpa using e.symm
    let g : X ⟶ Y := S.ofTag _ ht
    have eh : S.toLifts.map g = f := S.lifts.hom_ext (S.incl_ofTag _ _)
    exact Locally.all fun _ h => ⟨h ≫ g, by rw [S.toLifts.map_comp, eh]⟩
  cover X := by
    let v : C(X.base.space,G) := (S.lifts.label X).down
    refine (locally_const ((IsLocallyConstant.iff_continuous _).mpr
      v.continuous)).mono ?_
    rintro Y f ⟨a,ha⟩
    let g := ((S.tag (S.lifts.proj.map f))⁻¹ * a)⁻¹
    let Z := S.up (S.lifts.proj.obj Y)
    have e : S.lifts.label Y = ⟨.const _ g⁻¹⟩ := by
      refine ULift.ext _ _ (ContinuousMap.ext fun y => ?_)
      have h := (S.matches_lifts ..).mp (S.lifts.proj_matches f) y
      rw [locMap_map] at h
      exact h.trans ((congrArg (_ * ·) (ha y)).trans (inv_inv _).symm)
    have eg : ∃ j : Y ⟶ S.toLifts.obj ((S.move g).obj Z), IsIso j := by
      change ∃ j : S.lifts.test (S.incl.obj Z) (S.lifts.label Y) ⟶ _, IsIso j
      rw [e]
      obtain ⟨j,_,ij⟩ := S.lifts_move Z g
      exact ⟨j,ij⟩
    obtain ⟨j,hj⟩ := eg
    exact ⟨_, j, inv j ≫ f, by simp⟩

end Deck
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
