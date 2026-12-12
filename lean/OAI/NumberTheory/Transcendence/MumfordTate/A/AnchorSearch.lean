module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.ProperAnchor
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PeriodLocus
public import OAI.NumberTheory.Transcendence.Groups.RSys.Extract
public import OAI.NumberTheory.Transcendence.Eff.TensorESA

/-! # Anchor search

Given period data on any geometric system, we can find a proper
anchor together with an extraction formula for the group action.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate Deep
open scoped KZScope PeriodScope

namespace Anchor

/-- Qualitative inputs for searches on systems. -/
class Rich (pp : PP) : Prop where
  closed : GeoClosed (Geometric pp)
  comparison : AllSys (Geometric pp) (fun _ _ _ _ _ X => X.ComparisonResults)
  proper (a : ProperAnchor) (K : IntermediateField ℚ ℂ) [NumberField K] :
    Geometric pp K (a.sys pp K)
  generated {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
    (h : Geometric pp K X) :
    ∃ a : ProperAnchor, X.GeneratedBy (a.sys pp K)

/-- Supplied to an extraction test. -/
structure Extractor (n : Type) where
  anchor : ProperAnchor
  expr : TensorExpr
  left : Matrix n (expr.idx anchor.idx) ℚ
  right : Matrix (expr.idx anchor.idx) n ℚ

variable {K : IntermediateField ℚ ℂ} {n : Type}

instance [ERep n] : ERep (Extractor n) :=
  ⟨fun e => getE e.anchor ∧ₑ getE e.expr ∧ₑ getE e.left ∧ₑ getE e.right⟩

@[effect] lemma Extractor.projections : Can (
    ALL (n : Type) [ERep n], INPUT e : Extractor n,
      getE e.anchor ∧ₑ getE e.expr ∧ₑ getE e.left ∧ₑ getE e.right) := by
  eff_intro _ _ (e,h)
  eff_apply h

@[effect] lemma Extractor.enum [ProperAnchor.Searchable] :
    Can (EIX n, enumerate (Extractor n)) := by
  eff_intro' n
  eff_enum fun p : Σ a : ProperAnchor, Σ e : TensorExpr,
      Matrix n (e.idx a.idx) ℚ × Matrix (e.idx a.idx) n ℚ =>
    (⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩ : Extractor n)
  · exact fun e => ⟨⟨e.anchor,e.expr,e.left,e.right⟩,rfl⟩
  · eff
  · eff_intro p
    eff_change getE p.1 ∧ₑ getE p.2.1 ∧ₑ getE p.2.2.1 ∧ₑ getE p.2.2.2
    eff

variable [NumberField K] [DecidableEq n] [Fintype n]

abbrev Extractor.Ok (e : Extractor n) (pp : PP) (X : Sys K n) : Prop :=
  X.JointExtract (e.anchor.sys pp K) e.expr e.left e.right

theorem exists_extractor {pp : PP} [Rich pp] {X : Sys K n} (hX : Geometric pp K X) :
    ∃ e : Extractor n, e.Ok pp X := by
  obtain ⟨a,ha⟩ := Rich.generated hX
  obtain ⟨e,A,B,h⟩ := ha.exists_jointExtract
  exact ⟨⟨a,e,A,B⟩,h⟩

theorem compared {pp : PP} [Rich pp] {X : Sys K n} (hX : Geometric pp K X) :
    X.ComparisonResults :=
  Rich.comparison X hX

theorem compared_sum {pp : PP} [Rich pp] {X : Sys K n} (hX : Geometric pp K X)
    (a : ProperAnchor) : (X.sum (a.sys pp K)).ComparisonResults :=
  compared ((Rich.closed.tens K).sum hX (Rich.proper a K))

@[effect] lemma can_P_sum [KZPI] : Can (
    ALL K, EIX n, EIX m, ALL (X : Sys K n) (Y : Sys K m),
      getE X.P ⟶ₑ getE Y.P ⟶ₑ getE (X.sum Y).P) := by
  eff_intro' K n m X Y
  rw [RSys.sum_P]
  eff

/-- Common bundle of results for the algorithms on geometric systems. -/
class Toolkit : Prop where
  [esa : ESATheory]
  [gq : GQOrbit]
  [pi : PIAPI]
  [kz : KZAPI]
  [kzp : KZPI]
  [frame : FrameKZ]
  [search : ProperAnchor.Searchable]

attribute [instance 100] Toolkit.esa Toolkit.gq Toolkit.pi Toolkit.kz Toolkit.kzp
  Toolkit.frame Toolkit.search

theorem Toolkit.assemblyStep [ESATheory] [GQOrbit] [PIAPI] [KZAPI] [KZPI]
    [FrameKZ] [ProperAnchor.Searchable] : Toolkit where

/-- Effective binder for a geometric system with period data. -/
scoped macro "EGEO " pp:ident ppSpace K:ident ppSpace n:ident ppSpace X:ident ", "
    t:term : term =>
  `(ENF $K, EIX $n, ALL ($X:ident : Sys $K $n) (_ : Geometric $pp $K $X),
    getE ($X).P ⟶ₑ $t)

variable [Toolkit] (pp : PP) [Rich pp]

theorem can_extractor : Can (EGEO pp K n X, FIND e : Extractor n, e.Ok pp X) := by
  eff_intro' K n X hX
  eff_search
  · exact exists_extractor hX
  · eff
  eff_intro e
  eff_apply can_semi_of_decide
  eff_apply esa.decide
  eff_have := can_esa_group K _ _ (compared_sum hX e.anchor)
  · eff
  · eff
  · eff
  unfold Extractor.Ok RSys.JointExtract
  simp only [RSys.mem_joint]
  esa_eff

omit [Rich pp] in
/-- To show an algorithm on period input it suffices to work in the
convenient binder format. -/
theorem sysReduction (D : SysData) (h : Can (EGEO pp K n X, D K X)) :
    SysReduction (sysPeriodData (Geometric pp)) D := by
  eff_intro' K n X +_ +_ +a
  eff_apply h K n X (geo_of_sysPeriodData a.can)
  · eff
  · eff
  eff_apply sysPeriod_P (Geometric pp) <;> eff

end Anchor

end OAI.NumberTheory.Transcendence.Effective
