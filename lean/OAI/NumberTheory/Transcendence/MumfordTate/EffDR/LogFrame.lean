module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Setup
public import OAI.NumberTheory.Transcendence.Geo.Log.SnPair

/-! # Log structures of integral certificates

Termwise and functorial; open cube directions are strict.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogSch

open Filter Topology

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : Set X} {V : Set Y}

lemma divisorialMap_strict_open (h : Set.MapsTo f U V) (e : U = f ⁻¹' V) :
    (divisorialMap f h).IsStrict := by
  subst U
  intro x
  apply Prelog.Hom.IsStrict.of_bijective
  have b : Function.Bijective (f.mapOs x) :=
    ConcreteCategory.bijective_of_isIso (f.stalkMap x)
  refine ⟨fun _ _ eq => Subtype.ext (b.1 (congrArg Subtype.val eq)),?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨a,rfl⟩ := b.2 a
  refine ⟨⟨a,?_⟩,rfl⟩
  change a ∈ divisorialSub Y V (f x)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [mem_divisorialSub Y _ hs, ← f.isOpenEmbedding.map_nhds_eq, eventually_map]
  exact ((mem_divisorialSub X _ (hs.map f x)).mp ha).mono fun y hy hv =>
    (isUnit_map_iff (f.mapOs y) _).mp (hy hv)

end OAI.NumberTheory.Transcendence.LogSch

namespace OAI.NumberTheory.Transcendence.IntegralSearch.Frame

open Cube LogSch LogFam

variable {I : Type} [SmallCategory I]

section
variable {S : Scheme.{0}} {U : I ⥤ Scheme} (B : I ⥤ SFT S) (ι : U ⟶ B ⋙ SFT.forget S)

@[implicit_reducible]
def divLog : I ⥤ LogFam (units S) where
  obj i := ⟨divisorial (B.obj i).X (Set.range (ι.app i)), toUnits _ (B.obj i).π⟩
  map f := homMk (divisorialMap (B.map f).hom (by
    rintro _ ⟨x,rfl⟩
    exact ⟨U.map f x, congrArg (fun g => g x) (ι.naturality f)⟩))
    (toUnits_ext (B.map f).over)
  map_id i := hom_ext (fromDivisorial_ext (congrArg SFT.Hom.hom (B.map_id i)))
  map_comp f g := hom_ext (fromDivisorial_ext (congrArg SFT.Hom.hom (B.map_comp f g)))

lemma divLog_strict {i j} (f : i ⟶ j) (h : IsOpenImmersion (B.map f).hom)
    (sq : IsPullback (ι.app i) (U.map f) (B.map f).hom (ι.app j)) :
    ((divLog B ι).map f).hom.IsStrict :=
  divisorialMap_strict_open (B.map f).hom
    (fun _ hx => show _ ∈ _ from (Set.ext_iff.mp (SnPair.range_pullback sq.flip) _).mp hx)
    (SnPair.range_pullback sq.flip)

end

section
variable (F : Frame I)

abbrev incB := Functor.whiskerRight F.j (SFT.forget _)

abbrev incM := F.incB ≫ F.m.toNat

abbrev lu := F.U ⋙ ofSFT _

abbrev lb := divLog F.B F.incB

abbrev lm := divLog F.M F.incM

lemma pair_log (h : F.projective) : F.pair h ⋙ SnPair.log _ = F.lb := rfl

def forget : F.lu ⟶ F.lb where
  app i := homMk
    (fromUnits _ (F.j.app i).hom (fun x => trivialAt_divisorial _ ⟨x,rfl⟩))
    (toUnits_ext (F.j.app i).over)
  naturality _ _ g := hom_ext (fromUnits_ext (F.incB.naturality g))

lemma pair_logJ (h : F.projective) :
    Functor.whiskerLeft (F.pair h) (SnPair.logJNat _) = F.forget := rfl

def forgetMap : DMap F.lu F.lb (unitsMap (Sp.map (RingHom.id _))) :=
  (DMap.ofHom F.forget).castBase (by rw [Sp.map_id, unitsMap_id])

def generic : DMap F.lb F.lm (unitsMap gen) where
  app i := ⟨divisorialMap (F.m.app i).hom
    (by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩), toUnits_ext (F.m.app i).over⟩
  naturality g := fromDivisorial_ext (F.m.naturality g)

end

namespace Cech

variable {J : Type} [SmallCategory J] {ι : Type} {F : Frame (J × Cube ι)} (h : F.Cech)

include h

lemma strict_lb (j : J) (a : Cube ι) : ((vertex F.lb j).map (stop a)).hom.IsStrict :=
  divLog_strict F.B F.incB (Prod.mkHom (𝟙 j) (stop a)) ((h.B j).1 _) (h.restrict j a)

lemma strict_lm (j : J) (a : Cube ι) : ((vertex F.lm j).map (stop a)).hom.IsStrict :=
  divLog_strict F.M F.incM (Prod.mkHom (𝟙 j) (stop a)) ((h.M j).1 _)
    ((h.restrict j a).paste_horiz (F.m.comm (Prod.mkHom (𝟙 j) (stop a))).pb)

end Cech

end OAI.NumberTheory.Transcendence.IntegralSearch.Frame
