module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Nominal

/-!
# Passbook nominality from the plain chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap

open Lander Supply Custodian Wall
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
variable {I : Type} {U : UFrame I}
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
variable [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
variable [Serre.Available.{0}]
variable {b : Album x U} {a : b.Snap}

variable {q : l.Quake} {h : q.SoundWave} {A : Ordnance (q.form h)}
variable {j : ℕ} {g : Face} {t : q.Table h A}

lemma plain_nominal [Lab.BookLaw] (X : A.Rig) {N}
    (r : (a.plain j g t).Report N) (n : Seal.Mode)
    (w : ((b.run.years.scene U g a.m).sec n).Staffed) :
    ((b.run.years.scene U g a.m).sec n).P.Nominal
      (S.clock.polar (fun i : g => a.t.sched.color i)) := by
  have hp := (r.sends X trivial).valid n
  apply hp.nominal w
  intro u hu
  have hu' : S.clock.bleed (a.t.sched.paint g u) = 0 :=
    (S.clock.bleed_tint _ _ _).trans hu
  have hw : (q.dial h g (a.t.sched.paint g)).width u = 0 := by
    funext i
    rw [q.dial_width, hu', map_zero]
    rfl
  change X.farm.special.hrz ((q.dial h g (a.t.sched.paint g)).width u) = 0
  rw [hw, map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap
