module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MixedModels.Mixed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Uniform
public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.FRep.GlobalRes
import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.MixedTensor
import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.MixedBad
import OAI.NumberTheory.Langlands.WeightMonodromy.WDFields.Fields
import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.MixedFss
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.WD.FssOps
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FRep.GlobalBasic

/-!
# Proof of uniform fields in the mixed case
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mixed

open FRep

variable [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime]

/-- Expected properties from WD functoriality/exactness on geometric representations. -/
structure More (X : FRep (QpBar p) (AbsGal F)) : Prop where
  ss_char (v : FinPlace F) : (X.ss.wd v).r.char = (X.wd v).r.char
  clear (v : FinPlace F) : X.Good v → (X.wd v).N = 0
  tensor (v : FinPlace F) {V} : X.TensorGenerated V →
    (X.wd v).r.TensorGenerated (V.wd v).r
  res {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)
      (v : FinPlace K) (w : FinPlace F) : v.restrict f.base = w →
    ∃ h, ((X.wd w).r.comp h).Iso ((X.galRes f).wd v).r

def Extra : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → More X

variable [UniformModels]
variable {X : FRep (QpBar p) (AbsGal F)} (ι : AlgClosure ℚ →+* QpBar p)

private lemma build_field (aux : WDAuxiliary) (extra : Extra) (hx : X.Geometric) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧
      ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V} (v : FinPlace K),
        (X.galRes f).TensorGenerated V → DefinedWD ι D (V.wd v).fss := by
  obtain ⟨E, efd, ef⟩ := UniformModels.field ι
    ((aux hx).label (generated_ss .self)) X.semisimple_ss
  -- For each of the finitely many bad places, put all eigenvalues in one field.
  have alg (v) (g) : ∀ x ∈ (X.wd v).r.roots g, IsAlgebraic ℚ x := by
    have d := ef (.id _) (V := X.ss) (by rw [galRes_id]; exact withTate_self _) v
    rw [← WD.roots_fss, ← (fss_r ((extra hx).ss_char v)).roots, WD.roots_fss]
    exact (WDFields.roots d.rational g).self.algebraic
  let S := {v | ¬ X.Good v}
  have fin : S.Finite := hx.finitelyRamified.eventually_good
  have := fin.to_subtype
  choose A afd ha using fun w : S => allRoots_field ι (X.wd w.val).openKer (alg w.val)
  -- Field of all those eigenvalues, extended for descent.
  let B := E ⊔ ⨆ w, A w
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  obtain ⟨n, hn⟩ := aux.bound hx
  obtain ⟨D, leD, dfd, df⟩ := extend_bad ι B n
  refine ⟨D, dfd, ?_⟩
  intro K _ _ f V v h
  have hr := (aux hx).galRes f
  let w := v.restrict f.base
  by_cases hw : X.Good w
  · -- No monodromy. Use models for the globally semisimplified case.
    have gv := (aux hr).label h
    have hv := (hw.galRes (w := v) f rfl).tensorGenerated h
    have c : (X.ss.galRes f).char = (X.galRes f).char :=
      funext fun g => congrFun X.char_ss _
    exact WDFields.enlarge (le_sup_left.trans leD) (defined_clear
      (ef f (generated_shift (generated_of_char (withTate_self _) c) h) v)
      ((extra ((aux hr).label (generated_ss h))).clear v
        (hv.tensorGenerated (generated_ss .self)))
      ((extra gv).clear v hv) ((extra gv).ss_char v))
  · -- All spectra split.
    obtain ⟨u, hu⟩ := (extra hx).res f v w rfl
    have hb : AllRoots ι B (X.wd w).r :=
      (ha ⟨w, hw⟩).mono ((le_iSup A ⟨w, hw⟩).trans le_sup_right)
    exact df (((hb.comp u).transfer hu.tensorGenerated).transfer ((extra hr).tensor v h))
      (hn f v h)

theorem mixed_proof (aux : WDAuxiliary) (extra : Extra) : MixedModels := by
  intro F _ _ p _ X ι hx
  obtain ⟨D, fd, hd⟩ := build_field ι aux extra (aux hx).withTate
  refine ⟨D, fd, ?_⟩
  intro K _ _ f V v h
  exact hd f v (by rw [galRes_withTate]; exact h)
