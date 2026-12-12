module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrCell
public import OAI.NumberTheory.Transcendence.Geo.Spread.Models
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Crystalline comparisons for almost all p on proper cells over ℚ -/

public section

open AlgebraicGeometry Matrix CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence

open MumfordTate Groups Deep Crys

namespace Cell

variable {R : Type} [CommRing R]

/-- Realize as a cell on a small good diagram. -/
lemma exists_map_good (X : Cell (SchFT R))
    (h : ∀ j, Smooth (X.X j).π ∧ IsProjective (X.X j).π) :
    ∃ (J : Type) (_ : SmallCategory J) (D : J ⥤ SchFT R), Good D ∧
      ∃ A : Cell J, Nonempty (A.map D ≅ X) := by
  let D := inducedFunctor X.X
  refine ⟨_,_,D,⟨fun j => (h j).1, fun j => (h j).2⟩,?_⟩
  exact X.essImage_mapFunctor D (fun j => ⟨j, ⟨Iso.refl _⟩⟩)

namespace Frames

variable [ArtinKit] [Geo.DRComparison] [Spread.BasicFacts.{0}]
variable {pp : PP} [pp.Basic] {X : Cell (SchFT ℚ)} {s : ℚ →+* ℂ}
  {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

private abbrev sp : MorphismProperty Scheme.{0} := @Smooth ⊓ @IsProjective

omit [ArtinKit] [Geo.DRComparison] in
private lemma spreads_sp : Spread.Spreads sp := by
  let : Spread.Spreads (@Smooth.{0}) := Spread.BasicFacts.smooth
  let : Spread.Spreads (@IsClosedImmersion.{0}) := Spread.BasicFacts.closedImm
  exact ⟨fun hf hl hp =>
    (hf.spread (@Smooth.{0}) hl hp.1).and (hf.spread (@IsProjective) hl hp.2)⟩

omit [ArtinKit] [Geo.DRComparison] [Spread.BasicFacts] in
private lemma sp_stable : sp.IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth.{0}) (Q := @IsProjective)

lemma eventually_inverseCrystalline (r : X.Frames s i n) (hc : pp.Crystalline)
    (h : ∀ j, Smooth (X.X j).π ∧ IsProjective (X.X j).π) :
    ∀ᶠ p in cofinite, ∀ ι, (r.sys pp ⊥).InverseCrystalline p ι := by
  let : Spread.Spreads sp := spreads_sp
  let : sp.IsStableUnderBaseChange := sp_stable
  obtain ⟨_,ho⟩ := hc
  filter_upwards [Spread.cell_models sp X h] with p ⟨M,hM,⟨e⟩⟩ ι
  obtain ⟨_,_,_,hD,_,⟨e'⟩⟩ := M.exists_map_good hM
  have ha := ((M.isCart_bc _).lcomp e.hom).rcomp e'.inv
  obtain ⟨φ⟩ := ho.rational hD ha i
  have hu : (Arith.Local.stdEmb p).comp (algebraMap ℚ ℚ_[p]) = s := Subsingleton.elim ..
  exact (r.cr_rationalPhi p ι (X.isCart_bc _) (Subsingleton.elim ..)
    φ _ (along_d (X.isCart_bc _) hu r)).1

lemma eventually_cr_charpoly {A : SchFT ℚ} [Smooth A.π] [IsProjective A.π]
    (r : (single A).Frames s i n) (hc : pp.Crystalline) :
    ∀ᶠ p in cofinite,
      ∃ f : Polynomial ℚ,
        (∀ ι, ((r.sys pp ⊥).cr pPhi p ι).val.charpoly = f.map (algebraMap ℚ ℂ)) ∧
        ∀ z : ℂ, (f.map (algebraMap ℚ ℂ)).IsRoot z → ‖z‖^2 = (p.val : ℝ)^i := by
  let : Spread.Spreads sp := spreads_sp
  let : sp.IsStableUnderBaseChange := sp_stable
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop 2),
    Spread.sft_models sp A ⟨inferInstance,inferInstance⟩] with p hp ⟨M,hM,⟨e⟩⟩
  let D := (Functor.const (Discrete Unit)).obj M
  have hD : Good D := ⟨fun _ => hM.1, fun _ => hM.2⟩
  exact r.cr_charpoly_single p hc hp (Along.isCart_singleCart (A.cart _)) hD
    (((Along.isCart_singleCart (M.cart _)).lcomp ((singleFunctor _).map e.hom)).rcomp
      (mapSingleIso D ⟨()⟩).inv)

end Frames
end Cell
end OAI.NumberTheory.Transcendence
