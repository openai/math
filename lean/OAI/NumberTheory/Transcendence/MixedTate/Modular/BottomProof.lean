module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Bottom
import OAI.NumberTheory.Transcendence.Deep.Leading.Wedge

/-! # Range closure under wedge -/

public section

open OAI.NumberTheory.Transcendence Geo Cell AlgebraicGeometry

variable [Comparison] [Extraction]

namespace AlgebraicGeometry.SFT

variable {K : Type} [Field K] (s : K →+* ℂ) {X : SchFT K}
  [Smooth X.π] [IsQuasiProjective X.π]

attribute [local irreducible]
  DiffSpace.sections Deligne.extend extractD extractB

lemma extractB_mul_mem {i j k} (e : i+j=k)
    (x : (single X).F s i i) (y : (single X).F s j j) :
    X.extractB s i x * X.extractB s j y ∈ (X.extractB s k).range := by
  induction x using ((single X).isBC_periodF s i i).induction with
  | add _ _ h h' => rw [map_add, add_mul]; exact add_mem h h'
  | smul c x =>
    rw [map_smul, smul_mul_assoc, extractB_periodF]
    apply Submodule.smul_mem
    induction y using ((single X).isBC_periodF s j j).induction with
    | add _ _ h h' => rw [map_add, mul_add]; exact add_mem h h'
    | smul d y =>
      rw [map_smul, mul_smul_comm, extractB_periodF, ← asForm_wedge _ e]
      exact Submodule.smul_mem _ _ ⟨_, ExtendsLog.extractB s (ExtendsLog.wedge e
        (X.extendsLog_extractD s x) (X.extendsLog_extractD s y))⟩

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Analytic

theorem Bottom.assemblyStep [DrCmp] [GmPeriodDlog] : Bottom where
  mul := SFT.extractB_mul_mem _

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
