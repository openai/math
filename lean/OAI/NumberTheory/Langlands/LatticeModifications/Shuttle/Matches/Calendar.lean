module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Month
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Foam

/-!
# Heart germs amidst all complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

open Month

variable {X Y : Month U A}

@[instance_reducible] def seed (U : UFrame I) (A : I → Heart) :
    Month U A ⥤ (yard U A).Obj where
  obj X := skiff U X.val
  map f := pack _ _ (fun i => (up _).map (ink f i))
  map_id X := Stem.ext (by
    filter_upwards [year_pack (skiff U X.val) (skiff U X.val)
      (fun i => (up _).map (ink (𝟙 X) i)), ink_id X, year_id (skiff U X.val)] with i a b c
    rw [a,b,c]; exact (up _).map_id _)
  map_comp {X Y Z} f g := by
    let o (X : Month U A) := skiff U X.val
    let v {X Y} (f : X ⟶ Y) : o X ⟶ o Y := pack _ _ (fun i => (up _).map (ink f i))
    have p {X Y} (f : X ⟶ Y) :
        ∀ᶠ i in U.f, year (v f) i = (up _).map (ink f i) := year_pack ..
    change v (f ≫ g) = v f ≫ v g
    apply Stem.ext
    filter_upwards [p (f ≫ g),year_comp (v f) (v g),ink_comp f g,p f,p g] with i a b c d e
    rw [a,b,c,d,e]; exact (up _).map_comp ..

lemma year_seed (f : X ⟶ Y) :
    ∀ᶠ i in U.f, year ((seed U A).map f) i = (up _).map (ink f i) :=
  year_pack ..

instance : (seed U A).Additive where
  map_add {X Y f g} := Stem.ext (by
    filter_upwards [year_seed (f + g),
      year_add ((seed U A).map f) ((seed U A).map g), ink_add f g,
      year_seed f, year_seed g] with i a b c d e
    rw [a,b,c,d,e]; exact (up _).map_add)

local instance (C : Ac.{0}) [Abel C] [QLinear C] : (up C).Faithful :=
  ⟨fun e => (Db.Law.seed C).faithful e⟩

local instance (C : Ac.{0}) [Abel C] [QLinear C] : (up C).Full :=
  ⟨fun f => (Db.Law.seed C).full f⟩

instance : (seed U A).Faithful where
  map_injective {X Y} {f g} h := Month.ext (by
    filter_upwards [year_seed f,year_seed g] with i a b
    exact (up _).map_injective (by rw [← a,← b,h]))

instance : (seed U A).Full where
  map_surjective {X Y} f := by
    let k i : Mor (X.val i) (Y.val i) := (up _).preimage (year f i)
    exact ⟨jot X Y k,Stem.ext (by
      filter_upwards [ink_jot X Y k, year_seed (jot X Y k)] with i a b
      rw [b,a]; exact (up _).map_preimage _)⟩

lemma neg_seed (X Y : Month U A) :
    (yard U A).NoNeg ((seed U A).obj X) ((seed U A).obj Y) :=
  Stem.noNeg (.of_forall fun i =>
    (price _).noNeg_heart (unit _ (X.val i)) (unit _ (Y.val i)))

def Light (X : Month U A) : Prop :=
  ∃ M, ∀ᶠ i in U.f, len _ (X.val i) ≤ M

lemma Light.foam (x : Light X) : Foam (harbor U A) ((seed U A).obj X) where
  high := .of_forall fun i => (price _).high_mono (lands _ (X.val i)).1 (by norm_num)
  low := .of_forall fun i => (price _).low_mono
    ((integral _).pure_iHeart (unit _ (X.val i))).2 (by norm_num)
  bulk := let ⟨_,h⟩ := x
          ⟨⟨_,_,.of_forall fun i => lands _ (X.val i)⟩,_,
            h.mono (fun i k => (up_mass _ (X.val i)).le.trans k)⟩

abbrev night (U : UFrame I) (A : I → Heart) :=
  seed U A ⋙ (harbor U A).sail.h

def Fleeting (f : X ⟶ Y) :=
  Tendsto (fun i => bill (ink f i)) U.f (𝓝 0)

lemma Fleeting.night_iso [RoofLaw] {f : X ⟶ Y} (h : Fleeting f)
    (x : Light X) (y : Light Y) : IsIso ((night U A).map f) := by
  let a := harbor U A
  obtain ⟨Z,g,t⟩ := (yard U A).triCat.cone ((seed U A).map f)
  refine (a.sail.exact t).iso₁_iff.mpr (a.verdier.isZero_iff.mpr ⟨
    a.bulk_stable.right t.ext x.foam.bulk y.foam.bulk, h.congr' ?_⟩)
  filter_upwards [year_seed f,tri_year t] with i e s
  rw [e] at s
  exact (cost_up _).symm.trans ((price _).cost_eq s)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
