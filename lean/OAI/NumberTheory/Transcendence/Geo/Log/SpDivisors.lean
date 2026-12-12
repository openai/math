module

public import OAI.NumberTheory.Transcendence.Geo.Log.SNCDivisors
public import OAI.NumberTheory.Transcendence.Geo.Log.Chart
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-!
# Affine charts from principal ideals
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogSch

open Prelog

variable {A : Type} [CommRing A] {ι : Type*} (z : ι → A)

abbrev spLabels (i : ι) := Sp.ideal (Ideal.span {z i})

local notation "D" => spLabels z
local notation "L" => ofDivisors D

lemma spLabels_stalk (i : ι) (x : Sp A) :
    (spLabels z i).stalk x = Ideal.span {Sp.raw (z i) x} := by
  rw [spLabels, Sp.stalk_ideal, Ideal.map_span, Set.image_singleton, Sp.raw_apply]

def spGenerator (i : ι) (x : Sp A) : (L).M x :=
  ⟨Sp.raw (z i) x, _, mem_monomials D i, _, Sp.regAt_raw _ _, rfl,
    .of_forall (spLabels_stalk z i)⟩

def spLabelsHom (x : Sp A) :
    (free z).Hom ((L).log.stalk x) (spRing A x) :=
  freeHom (fun i => spGenerator z i x) (fun _ => rfl)

def spChart : Chart (free z).bundle (ofDivisors (spLabels z)) where
  stalk x := (spLabelsHom z x).bundle
  global_ring a U := Sheets.RegOn.good (s := Sp.raw a)
    (fun x _ => (Sp.regAt_raw a x).to𝒪)
  global_map m U := by
    let s : (L).log.Raw := fun x => (spLabelsHom z x).map m
    have e : (L).log.raw s = Sp.raw ((free z).α m) :=
      funext fun x => (spLabelsHom z x).comm m
    exact Sheets.RegOn.good (s := s) (fun x _ =>
      (ofDivisors_injective D).regAt_iff.mpr (e.symm ▸ (Sp.regAt_raw _ x).to𝒪))

lemma spChart_ring : (spChart z).ring = Sp.raw := rfl

@[simp] lemma spChart_geom : (spChart z).geom = 𝟙 (Sp A) := by
  refine Scheme.Hom.ext_spCoord _ _ ?_
  intro a
  rw [PLRingSh.Chart.spCoord_geom, Scheme.Hom.spCoord_def]
  exact (DFunLike.congr_fun (Scheme.Hom.id_rawMap (Sp A)) (Sp.raw a)).symm

lemma spChart_map_gen (i : ι) :
    (spChart z).map (FreeM.gen i) = spGenerator z i :=
  funext fun x => FreeM.lift_gen (fun j => spGenerator z j x) i

lemma spChart_isAffine {S : Scheme.{0}} {f : Sp A ⟶ S} (h : f.SNC (spLabels z)) :
    (spChart z).IsAffine where
  strict x :=
    (IsFreeChart.iff_strict (spLabelsHom z x) _ (fun i =>
      congrFun (spChart_map_gen z i) x)).mp
        (free_all (h.sncAt x) _ (fun i => spLabels_stalk z i x))
  iso := by rw [spChart_geom]; exact IsIso.id _

def spGeneratorSec (i : ι) : (L).log.Sections :=
  Sheets.mkGlobal _ _ (show (L).log.sheets.Global (spGenerator z i) by
    rw [← spChart_map_gen]
    exact (spChart z).global_map _)

lemma spGeneratorSec_apply (i : ι) (x : Sp A) :
    spGeneratorSec z i x () = spGenerator z i x := rfl

lemma spGenerator_α (i : ι) (x : Sp A) :
    (L).α x (spGenerator z i x) = Sp.raw (z i) x := rfl

end OAI.NumberTheory.Transcendence.LogSch
