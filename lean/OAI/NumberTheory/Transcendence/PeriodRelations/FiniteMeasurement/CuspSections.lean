module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSpark
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Basic

/-!
# Spark comparison

Port of the beacon part of `MumfordTate.M.Mark.Spark`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Hot
open Premeasurement AlgebraicGeometry CategoryTheory Betti
open MumfordTate.M
open scoped Polynomial

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}
variable {k : Type} [CommRing k] (s : k →+* ℂ)

local instance : CenterExcision := CenterExcision.assemblyStep

def fromAn (F : Cube ι ⥤ SFT (Sp k[X])) :
    (topSites.pre (F ⋙ SFT.anFunctor (point s 0))).Map (centerSites F) :=
  topSites.preMap (Functor.whiskerLeft F (Premeasurement.anCenter s))

variable {F : Cube ι ⥤ SFT (Sp k[X])} (b : Beacon F r)

lemma fromAn_zeta :
    (fromAn s F).restrict (Cube.baseCell ι) ℤ r b.zeta = (Premeasurement.anShell s b).zeta :=
  (Premeasurement.anShell s b).restrict_zeta b.center _ (b.center.pullback_maps _)

variable [AnRegular]

omit [LinearOrder ι] [Fintype ι] in
lemma regular_anShell : (Premeasurement.anShell s b).shell.Regular Shell.good :=
  (Premeasurement.anShell s b).shell.regular_preimage ((F.obj Cube.empty).π.anSupport (point s 0))
    (fun i => ⟨_,b.closed i,rfl⟩) (regular_support_closed (F.obj Cube.empty) (point s 0))

lemma existsUnique_spark (A : Type) [CommRing A] :
    ∃! x : (Cube.cell F).HB (point s 0) A r, Premeasurement.Spark s b x := by
  let e := onCube F (via (SFT.anFunctor (point s 0)) A) r
  have h := (Premeasurement.anShell s b).existsUnique_mark (Shell.excisive_singular A)
    (constClass Unit 1) (regular_anShell s b)
  obtain ⟨x,hx⟩ := h.exists
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨y,hx,fun _ hz => e.injective (h.unique hz hx)⟩

variable {b}

lemma Spark.zig_int {x : (Cube.cell F).HB (point s 0) ℤ r} (h : Premeasurement.Spark s b x) :
    Cell.Zig ((Cube.baseCell ι).mapS F (SFT.anFunctor (point s 0)) ℤ r x)
      ((fromAn s F).restrict (Cube.baseCell ι) ℤ r b.zeta) := by
  rw [fromAn_zeta]
  exact (Premeasurement.anShell s b).zig (regular_anShell s b) _ h

variable {A : Type} [CommRing A] {x : (Cube.cell F).HB (point s 0) A r}

theorem Spark.zig (h : Premeasurement.Spark s b x) :
    Cell.Zig ((Cube.baseCell ι).mapS F (SFT.anFunctor (point s 0)) A r x)
      ((fromAn s F).contra (Cube.baseCell ι) r (Int.castAddHom A) b.zeta) := by
  obtain ⟨z,hz⟩ := (existsUnique_spark s b ℤ).exists
  have : ((Cube.baseCell ι).map F).postS (SFT.anFunctor (point s 0)) r (Int.castAddHom A) z = x :=
    (existsUnique_spark s b A).unique (hz.post (Int.castRingHom A)) h
  rw [← this, Cell.mapS_postS]
  have k := (Spark.zig_int s hz).post (Int.castAddHom A)
  rwa [Sites.Map.contra_restrict, Sites.Map.comp_id] at k

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Hot
