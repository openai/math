module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sys
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global
public import OAI.NumberTheory.Langlands.Hyper.Trial
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Loc

/-!
# The trial of global labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites Hyper

variable {k : Type} [CommRing k] {X : Display k}
  {P L : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup L] [Module ℝ L]
  (E : Extension X P) (s : L →ₗ[ℝ] E.GL)
  {W : Submodule ℝ L}

/-- Extension with labels, as input to generator products. -/
abbrev trial : Trial ℝ X.Test L where
  A := asSys E.A
  M := asSys (E.L s)
  i := asHom (E.iL s)
  p := E.tag s
  natural _ _ := rfl
  zero _ _ := rfl

lemma trial_good (h : ∀ b, E.Has (s b)) : (E.trial s).Good X.J where
  inj := E.iL_injective s
  exact := (E.iL_tag_exact s _).mp
  surj _ b := locally_iff_loc.mp (E.tag_surjective s b (h b) _)

def entry {b} {d : Γₘ E.D} (hb : E.Global (s b) d) : Γₘ (E.L s) :=
  Γₘ.mk (fun Y => ⟨(b,d.app Y),(E.mem_lsub s).mpr (hb Y)⟩)
    (fun u => Subtype.ext (Prod.ext rfl (d.natural u)))

lemma global_mem (h : (E.trial s).Detected X.J W) {b d} (hb : E.Global (s b) d) :
    b ∈ W :=
  h.global b (E.entry s hb).app (E.entry s hb).natural (fun _ => rfl)

variable (printLift : W →ₗ[ℝ] Γₘ E.D)
  (h : ∀ b, E.Global (s b.val) (printLift b))

def trial_solve (h : ∀ b, E.Global (s b.val) (printLift b)) : (E.trial s).Solve W where
  y Y := {
    toFun b := (E.entry s (h b)).app Y
    map_add' x y := Subtype.ext (Prod.ext rfl
      (congrArg (fun z => z.app Y) (printLift.map_add x y)))
    map_smul' c x := Subtype.ext (Prod.ext rfl
      (congrArg (fun z => z.app Y) (printLift.map_smul c x)))
  }
  over _ _ := rfl
  natural u b := (E.entry s (h b)).natural u

lemma trial_solve_val (Y b) : ((E.trial_solve s printLift h).y Y b).val =
    (b.val,(printLift b).app Y) := rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
