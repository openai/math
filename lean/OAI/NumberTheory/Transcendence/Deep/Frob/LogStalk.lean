module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch

/-! # Stalks on log schemes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace LogSch

variable {S T U : LogSch}

/-- Stalk with pre-log ring API. Definitionally `S.PL.stalk x`.
The unfolded type name here can help synthesis of the `CommRing` instance. -/
abbrev stalk (S : LogSch) (x : S.X) : PLRing :=
  { A := S.X.Os x
    log := S.log.stalk x }

namespace Hom

abbrev stalkMap (f : S ⟶ T) (x : S.X) : (T.stalk (f.hom x)).Hom (S.stalk x) :=
  f.pl.stalk x

/-- Variant with specified target point. -/
def stalkMap' (f : S ⟶ T) (x : S.X) (y : T.X) (h : f.hom x = y) :
    (T.stalk y).Hom (S.stalk x) where
  ring := f.hom.mapOs' x y h
  log := (f.log.stalk' x y h).ofEq (by subst y; rfl)

lemma stalkMap'_rfl (f : S ⟶ T) (x : S.X) :
    f.stalkMap' x _ rfl = f.stalkMap x := rfl

lemma rawMap_apply' (f : S ⟶ T) (m : T.log.Raw) (x : S.X) (y : T.X) (h : f.hom x = y) :
    f.rawMap m x = (f.stalkMap' x y h).map (m y) :=
  f.log.rawMap_apply' m x y h

lemma id_stalkMap (x : S.X) : (𝟙 S : S ⟶ S).stalkMap x = PLRing.Hom.id _ :=
  PLRing.Hom.ext (Scheme.Hom.id_mapOs x) rfl

lemma comp_stalkMap (f : S ⟶ T) (g : T ⟶ U) (x : S.X) :
    (f ≫ g).stalkMap x = (f.stalkMap x).comp (g.stalkMap (f.hom x)) :=
  PLRing.Hom.ext (f.hom.comp_mapOs g.hom x) rfl

lemma comp_stalkMap' (f : S ⟶ T) (g : T ⟶ U)
    (x : S.X) (y : T.X) (z : U.X) (h : f.hom x = y) (k : g.hom y = z) :
    (f ≫ g).stalkMap' x z ((congrArg g.hom h).trans k) =
      (f.stalkMap' x y h).comp (g.stalkMap' y z k) := by
  subst y z
  exact comp_stalkMap f g x

lemma IsStrict.stalkMap' {f : S ⟶ T} (hf : f.IsStrict)
    (x : S.X) (y : T.X) (h : f.hom x = y) :
    (f.stalkMap' x y h).log.IsStrict := by
  subst y
  exact hf x

end Hom
end LogSch

namespace LogFam.Map

variable {S T : LogSch} {u : S ⟶ T} {A : LogFam S} {B : LogFam T} (f : A.Map B u)

lemma w_apply (x : A.X) :
    B.π.hom (f.hom.hom x) = u.hom (A.π.hom x) :=
  congrArg (fun k : A.X ⟶ T.X => k x) f.w_hom

lemma w_stalk (x : A.X) :
    (f.hom.stalkMap x).comp (B.π.stalkMap (f.hom.hom x)) =
      (A.π.stalkMap x).comp (u.stalkMap' _ _ (f.w_apply x).symm) := by
  rw [← LogSch.Hom.stalkMap'_rfl, ← LogSch.Hom.stalkMap'_rfl B.π,
    ← LogSch.Hom.stalkMap'_rfl A.π, ← LogSch.Hom.comp_stalkMap',
    ← LogSch.Hom.comp_stalkMap']
  congr 1
  exact f.w

end LogFam.Map
end OAI.NumberTheory.Transcendence
