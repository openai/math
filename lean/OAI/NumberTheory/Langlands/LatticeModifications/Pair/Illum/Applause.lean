module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Recount
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.RegaliaProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.Ringing.LoopWalk
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.SleeveRule
import OAI.NumberTheory.Langlands.Calibration.Directions

import OAI.NumberTheory.Langlands.MassBasic

/-!
# Recounting via invitations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Lab

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable {κ : TFun N f.K} {c : Seal.Mode}


open Calibration

variable [CastLaw] [CanvasLaw] [RideLaw] [Law.Calc] [Law.PortCriterion]
  [Rollout.Tools] [InvitationLaw] [DayLaw]
  [TensorMeasured N] [AllLengths N]

lemma applause {p s d} [U.CI] (age : (f.years I).Age U p s d F m)
    (g : Greeting (κ.seq f.t)) {h : (f.years I).Hum κ}
    (warm : (h.rail U c F m).Warm)
    (b : StarFinder f U F m c) {e : Spool f U} (k : Camera e b.focus) :
    (h.rail U c F m).host
      (k.showpiece.restrict ((κ.seq f.t).seq (U.rankedDiagT f.H))) := by
  obtain ⟨_,_⟩ := InvitationLaw.valid g.join
  let O := f.bare U F m c
  obtain ⟨_,a⟩ := warm
  obtain ⟨_,hb⟩ := k.billboard
  have : O.fol.U.CI := inferInstanceAs U.CI
  have reg : h.cart.Regalia (f.binding I) (κ.seq f.t) :=
    ⟨fun _ => f.scale, fun _ => f.sound, fun _ => ⟨AI.refl _⟩, fun _ => g.rote⟩
  exact Folio.Headline.patron (F := O.fol) (L := O.L) (R := e.step) (z := e.z)
    (n := b.focus.l) (f := b.focus.ready)
    reg a.open' age.prod b.sharp hb

omit [Serre.Available] [Db.Law] in
lemma recount [TimeLaw] [BookLaw] : RecountLaw where
  valid := by
    intro I U _ _ f A p s F G i c N _ _ _ _ _ κ h hg ring hi χ v b
    have := ring.ci
    obtain ⟨d,age⟩ := ring.once.grown hi
    intro e k a u r z hz ι _ dims pl band bd fit
    let P := (f.bare U F i.data c).venue.P.price z
    have adm : Calibration.Admits (k.invite (κ.seq f.t)) P χ :=
      v.ribbon (applause age hg.greeting v.warm b k.toCamera) z hz
    constructor
    · obtain ⟨_,r₁,h₁⟩ := vector_of_dir adm.1
      obtain ⟨_,r₂,h₂⟩ := vector_of_dir adm.2
      refine ⟨max (r₁+r₂) 1, by positivity, fun x => ?_⟩
      change _ ≤ _ * P.mass x
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (P.mass_nonneg x))
      rw [add_mul]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₁ x) (h₂ x))
    · intro L hl bd
      have tm := TimeLaw.accelerates hg.bright ring hi b k u r hz fit
      exact tm.cquotes hg.greeting hg.hc hl (fun _ => adm) (fun _ => bd)
        (fun _ _ i => v.sleeve.tendsto i.some)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
