module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI

/-!
# Pushing cells along a restriction of scalars

We simply view schemes over S as schemes over R by postcomposing the structure
map. An effective finite presentation of the map (`RingView`) gives canonical
frames.

Here:

* `v.postCell A` and the pushforward of a morphism use `v.postFunctor`;
* `v.toPostCell A` is the cocartesian arrow (`Cell.toPost`);
* `v.descPost` and `v.vertDesc` are the induced maps from a pushforward
  (`Cell.Along.descPost` and `...vertDesc`).

To switch to the unframed statements using `SFT.postFunctor` one can use definitional
equality with some care for instances (the frame depends on the ring view).
It may be useful to set

```
attribute [local implicit_reducible] RingView.postFunctor SFT.postFunctor
```
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective
open Cell

namespace RingView

variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (v : RingView φ)

abbrev postCell (A : Cell (SchFT S)) : Cell (SchFT R) :=
  A.map v.postFunctor

abbrev postCellMap {A B : Cell (SchFT S)} (f : A ⟶ B) :
    v.postCell A ⟶ v.postCell B :=
  Cell.mapMap v.postFunctor f

@[implicit_reducible]
def toPostCell (A : Cell (SchFT S)) : Along A (v.postCell A) (Sp.map φ) :=
  letI := v.sft
  A.toPost (Sp.map φ)

@[implicit_reducible]
def descPost {A : Cell (SchFT S)} {T : Scheme.{0}} {B : Cell (SFT T)} {w : Sp S ⟶ T}
    (f : Along A B w) (u : Sp R ⟶ T) (e : Sp.map φ ≫ u = w) :
    Along (v.postCell A) B u :=
  letI := v.sft
  f.descPost (Sp.map φ) u e

@[implicit_reducible]
def vertDesc {A : Cell (SchFT S)} {B : Cell (SchFT R)} (f : Along A B (Sp.map φ)) :
    v.postCell A ⟶ B :=
  letI := v.sft
  f.vertDesc

lemma descPost_unique {A : Cell (SchFT S)} {T : Scheme.{0}} {B : Cell (SFT T)}
    {w : Sp S ⟶ T} (f : Along A B w) (u : Sp R ⟶ T) (e : Sp.map φ ≫ u = w)
    (x : Along (v.postCell A) B u) :
    x = v.descPost f u e ↔ (v.toPostCell A).comp' x w e = f := by
  let := v.sft
  change Along (A.post (Sp.map φ)) B u at x
  change x = f.descPost _ _ _ ↔ (A.toPost (Sp.map φ)).comp' x w e = f
  constructor
  · rintro rfl
    exact f.descPost_fac _ _ _
  · intro h
    apply Along.base_injective
    rw [← cancel_epi (A.toPost (Sp.map φ)).base, Along.descPost_fac_base]
    rw [← Along.comp'_base _ _ w e, h]

end RingView

namespace CellPostEff

local macro "VIEW " R:ident ppSpace S:ident ppSpace φ:ident ppSpace v:ident ", " t:term : term =>
  `(ERING $R $S, INPUT ($φ:ident : $R →+* $S) ($v:ident : RingView $φ), $t)

variable [CellAPI] [ViewAPI]

-- These rules are already automatic.
example : Can (VIEW R S φ v, ECELL S A, cellData (v.postCell A)) := by eff

example : Can (VIEW R S φ v, ECELL S A B, INPUT f : A ⟶ B, getE (v.postCellMap f)) := by eff

@[effect] lemma toPostCell :
    Can (VIEW R S φ v, ECELL S A, getE (v.toPostCell A)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ φ v A _ _
  let := v.sft
  eff_change getE (v.toPostCell A).hom
  eff_apply CellEff.row _ _ _ (v.toPostCell A).hom (fun i => i)
    (fun i => FreeAbelianGroup.of (SFT.liftBC (X := A.X i)
      (Y := v.post (A.X i)) _ (𝟙 (A.X i).X) (Category.id_comp _)))
    (fun i => (A.toPost_hom_spot (Sp.map φ) i).toRow)
  all_goals eff (full)

@[effect] lemma descPost :
    Can (VIEW R S φ v, ERING T, ECELL S A, ECELL T B,
      INPUT (w : Sp S ⟶ Sp T) (f : Along A B w) (u : Sp R ⟶ Sp T),
      ALL e, getE (v.descPost f u e)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ φ v _ _ _ _ _ A _ _ B _ _ w f u e
  eff_search_eq fun x : Along (v.postCell A) B u => (v.toPostCell A).comp' x w e = f
  · exact fun x => (v.descPost_unique f u e x).symm
  · eff
  · eff

@[effect] lemma vertDesc :
    Can (VIEW R S φ v, ECELL S A, ECELL R B,
      INPUT f : Along A B (Sp.map φ), getE (v.vertDesc f)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ φ v _ _ _ _ _ _ f
  eff_change getE (v.descPost f (𝟙 _) (Category.comp_id _)).unvert
  eff

end CellPostEff
end OAI.NumberTheory.Transcendence.Effective
