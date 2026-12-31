module

public import OAI.NumberTheory.Langlands.FRep.Local
public import OAI.NumberTheory.Langlands.FRep.Localization

/-!
# Bloch–Kato Selmer groups

As in Paper 9, Definition art:selmer. We define directly in $\overline{\mathbf Q}_p$
cohomology; extension of scalars compatibility is treated separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

open scoped Classical in
/-- Conditions relaxed from finite to geometric on `T`. -/
def BK.gOn (T : Finset (FinPlace F)) (v : FinPlace F) : BK :=
  if v ∈ T then .g else .f

lemma BK.gOn_mem {T : Finset (FinPlace F)} {v} (h : v ∈ T) :
    BK.gOn T v = .g := ite_eq_left h

lemma BK.gOn_notMem {T : Finset (FinPlace F)} {v} (h : v ∉ T) :
    BK.gOn T v = .f := ite_eq_right h

@[simp] lemma BK.gOn_empty (v : FinPlace F) : BK.gOn ∅ v = .f :=
  BK.gOn_notMem (Finset.notMem_empty _)

namespace FRep

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

section

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F))

/-- The family of local conditions specified by labels. -/
def conditions (b : FinPlace F → BK) : X.LocalFamily :=
  fun v => (X.loc v).localCondition p (b v)

/-- Selmer group for a family of label conditions. -/
def selmerBy (b : FinPlace F → BK) : Submodule E X.H1 :=
  X.selmerWith (X.conditions p b)

/-- $H^1_{g,T}$, using condition g on `T` and f everywhere else. -/
def selmerOver (T : Finset (FinPlace F)) : Submodule E X.H1 :=
  X.selmerBy p (BK.gOn T)

lemma mem_selmerBy (b) (c) :
    c ∈ X.selmerBy p b ↔ ∀ v, X.locH1 v c ∈ (X.loc v).localCondition p (b v) :=
  X.mem_selmerWith _ _

lemma mem_selmerOver (T) (c) :
    c ∈ X.selmerOver p T ↔
      ∀ v, X.locH1 v c ∈ (X.loc v).localCondition p (BK.gOn T v) :=
  X.mem_selmerBy p _ _

end

variable {p} (X : FRep (QpBar p) (AbsGal F))

/-- $H^1_{g,T}$; in particular $H^1_f$ is `selmer ∅`. -/
abbrev selmer := X.selmerOver p

lemma mem_selmer (T) (c) :
    c ∈ X.selmer T ↔ ∀ v, X.locH1 v c ∈ (X.loc v).localCondition p (BK.gOn T v) :=
  X.mem_selmerOver p T c

lemma mem_selmer_empty (c) :
    c ∈ X.selmer ∅ ↔ ∀ v, X.locH1 v c ∈ (X.loc v).localCondition p .f := by
  simp only [mem_selmer, BK.gOn_empty]

/-- Union (as a subspace) over all finite `T`. For geometric `X`, this
is geometric Ext¹ of the trivial representation by `X`; the criterion
in terms of geometricity of the extension is proved separately. -/
def geomExt : Submodule (QpBar p) X.H1 := ⨆ T, X.selmer T

lemma selmer_le_geomExt (T) : X.selmer T ≤ X.geomExt := le_iSup _ T

end FRep
end OAI.NumberTheory.Langlands
