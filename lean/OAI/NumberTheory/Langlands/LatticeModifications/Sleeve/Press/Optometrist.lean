module

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Optical
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pressing
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Eyeglass
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Oration
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Prize
import OAI.NumberTheory.Langlands.LatticeModifications.Economy
import OAI.NumberTheory.Langlands.CatClimb

/-!
# Optics of a neutral chamber at a quest aperture
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Press
variable {e : Staff M} {j : Jubilee P}

variable {c : Quest.CurtainFor r} {h : ℚ}

omit [Serre.Available] in
private lemma reversed {C D : Ac} {X Y : C} {X' Y' : D} {f : Mor X Y} {g : Mor X' Y'}
    {F : AF C D} {i : IsoA (F X) X'} {j : IsoA (F Y) Y'}
    (e : F.atMor i j f = g) :
    g ≫ₐ j.inv = i.inv ≫ₐ F.map f := by
  rw [←e,AF.atMor,Mor.seq_assoc,Mor.seq_assoc,j.hom_inv,Mor.seq_aid]

lemma seen (s : Quest.Shines r c h)
    {x : Qty} {u : Log r e j} {ys m d}
    (w : Quest.Snow P h x)
    (z : Swell M (Quest.station r) x u.box ys m d)
    (pos : Thick j.Ω)
    (eqn : ((press r e j).booth.chest u) = Quest.chest r j.Ω x u.box) :
    (press r e j).Seen h (washGlass s.fair.toGlass) (Quest.recipe r c h) x u := by
  let := s.fair.ci
  let := Quest.bowl_complete r.U r.bare.lamp
  let := Quest.till_complete r.U r.lamp
  have ass := s.good.assembles (r.U.ranked_climb _) w z
  have read := s.earns pos w z eqn
  constructor
  · obtain ⟨b,rates⟩ := (ass _).iso_across read.assembly s.fair.scales
      read.ray.iso (fun _ => rfl)
    refine ⟨_,_,read.ray.iso.symm,b.symm,mirror_ray read.ray,?_⟩
    intro t
    have h := reversed (rates t)
    exact h
  · intro z _ dead
    refine (ass z).attains.trans ?_
    have zero : Worth.mass z z = 0 := le_antisymm (le_of_not_gt dead) MeasureTheory.measureReal_nonneg
    simp only [Quest.fee,zero,zero_mul,mul_zero]

abbrev Rays (r : Cab M P) (e : Staff M) (j : Jubilee P) :=
  Lighthouse.Radiance (j.Q r) P.feather.paint
    ⟨j.H.price false j.X,false⟩ ⟨j.H.price true j.Y,true⟩
    (j.duo r e) (j.envelope r e.z)

lemma optical (s : Quest.Shines r c h) (pos : 0 < h) (thick : Thick j.Ω)
    (ray : Rays r e j) (valid : j.e.Valid) (rent : j.e.rent = P.rent) :
    (press r e j).Optical h (washGlass s.fair.toGlass) (Quest.recipe r c h) := by
  intro x balanced A m E d slot u awake
  have w := (Quest.snow_iff_broad valid rent).mpr
    (ray.row awake h ⟨pos,le_rfl⟩).broad
  have width : Lighthouse.width u = x := balanced
  refine seen s (width ▸ w) (Quest.swell_slot slot) thick ?_
  exact (Quest.booth_eq r _ _ u rfl rfl).trans (congrArg (Quest.chest r j.Ω · u.box) width)
