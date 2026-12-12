module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Extract
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm

/-! # Extracting forms in relative cohomology -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Geo Cx

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD


variable {K : Type} [Field K] {X Y : SchFT K} {i : ℤ} {f : Y ⟶ X}

lemma pairForm_mem_FD [LogGammaInj] {a : X.AlgForms.E i}
    (ha : X.ExtendsLog a) (hc : PairFormCycle f a 0) :
    pairForm f i a 0 ∈ (pair f).FD i i := by
  rw [pairForm, Cx.Hom.H_cl _ hc.cycle_mk]
  refine AsLog.mem_FD (.mk ?_) (hc.cycle_mk.map _)
  rintro (x | x) j e
  · change 1 + j = i at e
    have : j = i - 1 := by omega
    subst j
    rw [cohPairIso_inv_inl]
    exact ⟨Y.extendsLog_zero _, fun _ => rfl⟩
  · change 0 + j = i at e
    rw [zero_add] at e
    subst j
    rw [cohPairIso_inv_inr]
    exact ⟨ha, fun h => (lt_irrefl _ h).elim⟩

/-- Extract the logarithmic form representing a relative class of Hodge level i. -/
def pairExtractD (f : Y ⟶ X) (i : ℤ) :
    (pair f).FD i i →ₗ[K] X.AlgForms.E i :=
  X.extractD i ∘ₗ (pullD i (inCone (singleMap f))).restrict (fun _ h => pullD_mem_FD _ h)

lemma pairExtractD_apply (x : (pair f).FD i i) :
    pairExtractD f i x =
      X.extractD i ⟨pullD i (inCone (singleMap f)) x, pullD_mem_FD _ x.property⟩ := rfl

variable [Smooth X.π] [IsQuasiProjective X.π]

section Extraction

variable [Extraction] (s : K →+* ℂ)
include s

lemma extendsLog_pairExtractD (x : (pair f).FD i i) :
    X.ExtendsLog (pairExtractD f i x) :=
  SFT.extendsLog_extractD s _

lemma pairExtractD_pairForm {a : X.AlgForms.E i}
    (ha : X.ExtendsLog a) (hc : PairFormCycle f a 0) :
    pairExtractD f i ⟨_, pairForm_mem_FD ha hc⟩ = a :=
  SFT.extractD_eq s _ ha (inCone_pairForm hc).symm

end Extraction

variable [Smooth Y.π] [IsQuasiProjective Y.π]

lemma effectiveSQP_pair (f : Y ⟶ X) : (pair f).EffectiveSQP where
  smooth
    | .inl _ => ‹Smooth Y.π›
    | .inr _ => ‹Smooth X.π›
  qp
    | .inl _ => ‹IsQuasiProjective Y.π›
    | .inr _ => ‹IsQuasiProjective X.π›
  nn
    | .inl _ => (zero_le_one (α := ℤ))
    | .inr _ => le_rfl

variable [Extraction] (s : K →+* ℂ)
include s

lemma cohPairIso_extractD (x : (pair f).FD i i) :
    (cohPairIso (NΓ K) f).hom.f i ((pair f).extractD i x) =
      fiber.mk (pairExtractD f i x) 0 := by
  apply Prod.ext
  · rw [pairExtractD_apply, SFT.extractD_apply,
      ← pull_extractD s (effectiveSQP_single X) (effectiveSQP_pair f)]
    exact congrArg (fun g => g.f i ((pair f).extractD i x))
      (cohPairIso_π (NΓ K) f)
  · exact (asLog_extractD s (effectiveSQP_pair f) x (.inl ()) (i-1)).2 (by omega)

lemma pairFormCycle_pairExtractD (x : (pair f).FD i i) :
    PairFormCycle f (pairExtractD f i x) 0 := by
  have hy := (cycle_extractD s (effectiveSQP_pair f) x).map (cohPairIso (NΓ K) f).hom
  rwa [cohPairIso_extractD s, fiber.cycle_mk] at hy

lemma pairForm_pairExtractD (x : (pair f).FD i i) :
    pairForm f i (pairExtractD f i x) 0 = x.val := by
  rw [pairForm, ← cohPairIso_extractD s, ← Cx.Hom.H_cl _ (cycle_extractD s (effectiveSQP_pair f) x),
    iso_hom_inv_H_apply, fromForms_extractD s (effectiveSQP_pair f)]

lemma injective_pairExtractD : Function.Injective (pairExtractD f i) :=
  fun x y e => Subtype.ext (by rw [← pairForm_pairExtractD s, ← pairForm_pairExtractD s, e])

end OAI.NumberTheory.Transcendence.Cell
