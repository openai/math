module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LiftCases
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Place evaluation arena

The WD operations for the comparisons on simple pieces live over an
`EvalArena`, to isolate what's needed for the proof by dévissage.
Construct the away arena here: trace-OK is enough for local geometricity.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}

variable (v : FinPlace F)

lemma sums (geo : ∀ A, Embeds A X → (A.loc v).LocalGeometric) : X.WDSums v where
  zero := localWD_zero
  iso e i :=
    (geo _ e).localWD_iso (geo _ (i.symm.embeds.trans e)) (i.loc v)
  prod e :=
    (geo _ ((ses_prod ..).embeds.trans e)).localWD_prod
      (geo _ ((ses_prod ..).embeds.trans ((prod_comm ..).embeds.trans e)))

lemma arena_away (hv : v.p.val ≠ p) :
    EvalArena v (fun X : FRep (QpBar p) (AbsGal F) => X.TraceOK) := by
  have geo (X : FRep (QpBar p) (AbsGal F)) (h : X.TraceOK) : (X.loc v).LocalGeometric :=
    ⟨h.isContinuous.loc v, fun e => (hv (by rwa [v.resChar_comp] at e)).elim⟩
  refine ⟨id, fun h => sums v (fun _ e => geo _ (h.of_embeds e)),
    fun h e => h.of_embeds e, fun h => h.tate, fun h d => ?_⟩
  rw [wd, loc_tate]
  exact (geo _ h).localWD_tate d

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
