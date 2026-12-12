module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.TicketEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.EvalEff
import OAI.NumberTheory.Transcendence.Eff.Cochain
import OAI.NumberTheory.Transcendence.Eff.Exact

/-! # Effective chart calculation in the certificate test -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Effective Evaluate Geo
open scoped EffectiveU

namespace Frame

section
variable {I : Type} [SmallCategory I] (F : Frame I) [Display F]

instance : Plan F.lm where
  sft i := (F.M.obj i).sft
  display i := Display.m (F := F) i
  faithful i := (F.lm.obj i).total.glob_inj (LogSch.divisorial_injective _ _)

instance : Plan F.lb where
  sft i := (F.B.obj i).sft
  display i := Display.b (F := F) i
  faithful i := (F.lb.obj i).total.glob_inj (LogSch.divisorial_injective _ _)

def toΓ (i : I) : (global F.lm i).A ≃+* Γ((F.M.obj i).X, ⊤) :=
  (gamma F.lm i).symm

lemma lm_range (i : I) (a) :
    a ∈ Set.range (global F.lm i).α ↔
      IsUnit (((F.j.app i).hom ≫ (F.m.app i).hom).appTop (F.toΓ i a)) :=
  LogSch.mem_divisorial_glob_range _ _ _

end

lemma stage_lm [AG] :
    Can (ECAT I, ECFRAME I F, INPUT i : I, stage F.lm i) := by
  eff_intro' I F i
  eff_split
  · eff_change schemeData (F.M.obj i)
    eff
  eff_intro (x,h)
  rw [lm_range, isUnit_iff_exists_inv]
  eff_change getE (F.toΓ i x) at h
  eff

lemma carrier_lm [AG] [EffectiveU] :
    Can (ECAT I, ECFRAME I F, INPUT (L : ℕ) (i : I), trayFrameData (carrier F.lm L i)) := by
  eff_intro' I F L i
  eff_apply eff_carrier I ℤ F.lm i L <;> eff [stage_lm]

lemma eff_generic [AG] :
    Can (ECAT I, ECFRAME I F, INPUT (L : ℕ) (i : I),
      getE (pull F.lm i F.lb L (algebraMap ℤ ℚ) F.generic).cx) := by
  eff_intro' I F L i
  eff_apply eff_pull
  all_goals try eff
  · eff_change schemeData (F.M.obj i)
    eff
  · eff_change schemeData (F.B.obj i)
    eff
  · eff_change fullMapData (F.B.obj i) (F.M.obj i) (F.m.app i).hom
    eff

lemma eff_forget [AG] :
    Can (ECAT I, ECFRAME I F, INPUT (L : ℕ) (i : I),
      getE (pull F.lb i (opens F.U) L (.id _) F.forgetMap).cx) := by
  eff_intro' I F L i
  eff_apply eff_pull
  all_goals try eff
  · eff_change schemeData (F.B.obj i)
    eff
  · eff_change schemeData (F.U.obj i)
    eff
  · eff_change fullMapData (F.U.obj i) (F.B.obj i) (F.j.app i).hom
    eff

section
variable {I : Type} [SmallCategory I] (F : Frame I)

/-- Synonym to access effective representations. -/
def thin (L p : ℕ) : Iᵒᵖ ⥤ Cx.{0} := F.chartFil L p

instance [Display F] (L p : ℕ) (i : Iᵒᵖ) (n : ℤ) :
    ERep (((F.thin L p).obj i).E n) :=
  inferInstanceAs (ERep (((carrier F.lm L i.unop).fil p).cx.E n))

variable {F}

def Room.writeForms {L : ℕ} (h : F.Room L) (p : ℕ) :
    Cx.NatX (F.thin L p) (F.U.op ⋙ NΓ ℚ) :=
  h.toForms p

def Room.emit {L : ℕ} (h : F.Room L) (p : ℕ) (i : I) :
    ((carrier F.lm L i).fil p).cx ⟶ₖ NForms.cx (F.U.obj i) :=
  (output i F.U F.permitsU h.atU).comp <|
    (pull F.lb i (opens F.U) L (.id _) F.forgetMap).cx.comp <|
      (pull F.lm i F.lb L (algebraMap ℤ ℚ) F.generic).cx.comp
        ((carrier F.lm L i).fil p).ι

-- Somewhat expensive elaboration: defeq going from pinned move to pointwise globe.
lemma Room.emit_eq {L : ℕ} (h : F.Room L) (p : ℕ) (i : I) :
    (h.writeForms p).app (.op i) = h.emit p i := rfl

end

def box (T : Cx.{0}) [∀ i, ERep (T.E i)] : ETask :=
  cxOps T ∧ₑ (INPUT n, enumerate (T.E n) ∧ₑ semiEqE (T.E n))

lemma box_carrier [AG] [EffectiveU] :
    Can (ECAT I, ECFRAME I F, INPUT (L p : ℕ) (i : I),
      box (((carrier F.lm L i).fil p).cx)) := by
  eff_intro' I F L p i
  eff_have := carrier_lm I F L i
  all_goals eff (unfoldVal := box)

@[effect] lemma thin_obj [AG] [EffectiveU] :
    Can (ECAT I, ECFRAME I F, INPUT L p i, box ((F.thin L p).obj i)) := by
  eff_intro' I F L p i
  eff_apply box_carrier I F L p i.unop <;> eff

@[effect] lemma thin_map [AG] :
    Can (ECAT I, ECFRAME I F, INPUT L p,
      INPUT (i j : Iᵒᵖ) (f : i ⟶ j), getE ((F.thin L p).map f)) := by
  eff_intro' I F L p i j f
  eff_change getE ((move F.lm j.unop L f.unop).fil p)
  eff_apply eff_move I ℤ F.lm j.unop i.unop f.unop L p
  all_goals try eff
  · eff_change schemeData (F.M.obj j.unop)
    eff
  · eff_change schemeData (F.M.obj i.unop)
    eff
  · eff_change fullMapData (F.M.obj j.unop) (F.M.obj i.unop) (F.M.map f.unop).hom
    eff

lemma eff_emit [AG] [EffectiveU] [UWords] :
    Can (ECAT I, ECFRAME I F, INPUT L p, ALL h : F.Room L,
      INPUT i, getE (h.emit p i)) := by
  unfold Room.emit
  eff [eff_output, eff_forget, eff_generic]

@[effect] lemma eff_write [AG] [EffectiveU] [UWords] :
    Can (ECAT I, ECFRAME I F, INPUT L p, ALL h : F.Room L,
      INPUT i : I, getE (show _ ⟶ₖ (NΓ ℚ).obj (.op (F.U.obj i)) from
        (h.writeForms p).app (.op i))) := by
  eff_intro' I F L p h i
  rw [h.emit_eq]
  eff_apply eff_emit I F L p h i <;> eff

end Frame

theorem Charts.assemblyStep [AG] [CellAPI] [ESATheory] [EDRSemi] [EffectiveU] [UWords] :
    Charts where
  semiReplays := by
    eff_intro' I F A L p h i x
    eff_change semi (∃ z, (A.map F.U).fromForms i
      ((A.cohAlong _ (h.writeForms p)).H i z) = x)
    eff

end OAI.NumberTheory.Transcendence.IntegralSearch
