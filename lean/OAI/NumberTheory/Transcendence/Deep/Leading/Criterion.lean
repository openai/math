module

public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGamma
public import OAI.NumberTheory.Transcendence.Deep.Leading.AsLog
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

/-!
# Criterion for Hodge filtration membership

If a class is represented by a cycle in global algebraic forms, all of
which extend logarithmically on good compactifications after any
pullback, and vanishing in form degrees below p, it belongs to F^p.
In particular this applies to dlog classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

attribute [local irreducible] Deligne.extend commonLift

variable {K : Type} [Field K] [LogGammaInj]

namespace OAI.NumberTheory.Transcendence.Geo

open Deligne

variable (K) (p : ℤ)

def commonToLog : Cx.NatX (restrictBasis (commonΓ K p)) (LogF K p) :=
  (LogΓFinto K p).comp (commonLift K p)

lemma commonToLog_open :
    ((LogOpen K).comp (Loginc K p)).comp (commonToLog K p) =
      restrictMap ((Ninto K).comp (commonIncl K p)) := by
  have e : (LogOpen K).comp (Loginto K) =
      (restrictMap (Ninto K)).comp (logsOpen DiffSpace.sections K) := logsMap_open _
  rw [commonToLog, Cx.NatX.comp_assoc, ← Cx.NatX.comp_assoc (Loginc K p), LogΓF_incl,
    Cx.NatX.comp_assoc, ← Cx.NatX.comp_assoc, e, Cx.NatX.comp_assoc,
    ← Cx.NatX.comp_assoc (logsOpen _ _), commonLift_spec]
  rfl

section
attribute [local semireducible] dR dRF dRinc dRunit dRFunit
attribute [local implicit_reducible] dR dRF

def commonToF : Cx.NatX (commonΓ K p) (dRF K p) :=
  (extendMap (commonToLog K p)).comp (fullUnit _)

lemma commonToF_incl :
    (dRinc K p).comp (commonToF K p) = (dRforms K).comp (commonIncl K p) := by
  rw [dRinc, commonToF, ← Cx.NatX.comp_assoc, ← extendMap_comp, commonToLog_open,
    fullUnit_naturality]
  rfl

lemma commonToF_res (S : SNC K) :
    (commonToF K p).app (op S.U) =
      ((dRFunit K p).snAt S).comp ((commonToLog K p).app (op S)) := by
  rw [commonToF, Cx.NatX.comp_app, fullUnit_app]
  exact congrArg (fun a => a.app (op S)) (unit_naturality (commonToLog K p))

end

end OAI.NumberTheory.Transcendence.Geo

attribute [local irreducible] commonToF

namespace OAI.NumberTheory.Transcendence.Cell

variable {A : Cell (SchFT K)} {i p : ℤ}

lemma fromForms_commonIncl (z) :
    A.fromForms i ((A.cohNat (commonIncl K p)).H i z) =
      A.incD i p ((A.cohNat (commonToF K p)).H i z) :=
  Cx.square_H_apply (show
    (A.cohNat (dRforms K)).comp (A.cohNat (commonIncl K p)) =
      (A.cohNat (dRinc K p)).comp (A.cohNat (commonToF K p)) from by
      rw [← cohNat_comp, ← cohNat_comp, commonToF_incl]) z

lemma AsLog.mem_FD {x : (A.coh (NΓ K)).E i} (h : A.AsLog p x)
    (hx : (A.coh (NΓ K)).Cycle x) :
    A.fromForms i ((A.coh (NΓ K)).cl x) ∈ A.FD i p := by
  obtain ⟨y, hy, rfl⟩ := h.cycle_lift hx
  rw [← Cx.Hom.H_cl _ hy, fromForms_commonIncl]
  exact ⟨_, rfl⟩

end OAI.NumberTheory.Transcendence.Cell

namespace AlgebraicGeometry

open OAI.NumberTheory.Transcendence.Cell

lemma SFT.ExtendsLog.mem_FD {X : SchFT K} {i : ℤ} {x : X.AlgForms.E i}
    (h : X.ExtendsLog x) (hx : X.AlgForms.Cycle x) :
    X.formsD i (X.AlgForms.cl x) ∈ (single X).FD i i := by
  rw [SFT.formsD_eq, Cx.Hom.H_cl _ hx]
  refine AsLog.mem_FD ?_ (hx.map _)
  rw [asLog_single_inv]
  exact ⟨h, fun l => (lt_irrefl _ l).elim⟩

lemma SFT.dlogD_mem_FD (X : SchFT K) (u : Γ(X.X, ⊤)ˣ) :
    X.dlogD u ∈ (single X).FD 1 1 :=
  (X.extendsLog_dlog u).mem_FD (X.cycle_dlog u)

variable (K) in
lemma Gm.dlogD_mem_FD :
    Gm.dlogD K ∈ (single (Gm K)).FD 1 1 :=
  (Gm K).dlogD_mem_FD _

end AlgebraicGeometry
