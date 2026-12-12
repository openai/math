module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Extract
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp

/-! # Bottom extraction over ℂ

For the comparison filtration F on complex Betti cohomology,
the bottom classes have distinguished representatives by smooth forms
(in fact holomorphic, logarithmic). We get them and identify
the integration pairing by extension of scalars.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence Analytic Geo Betti

variable {K : Type} [Field K]

namespace OAI.NumberTheory.Transcendence.Cell

/-- The period map restricted to F. -/
def periodF (A : Cell (SchFT K)) (s : K →+* ℂ) (i p : ℤ) :
    A.FD i p →ₛₗ[s] A.F s i p :=
  (A.period s i).restrict (fun _ => Submodule.mem_spanMap_of_mem _)

lemma periodF_val (A : Cell (SchFT K)) (s : K →+* ℂ) (i p : ℤ) (x) :
    (A.periodF s i p x).val = A.period s i x.val := rfl

lemma isBC_periodF [Comparison] (A : Cell (SchFT K)) (s : K →+* ℂ) (i p : ℤ) :
    IsBC s (A.periodF s i p) :=
  (A.isBC_period s i).restrict_spanMap (A.FD i p)

end OAI.NumberTheory.Transcendence.Cell

namespace AlgebraicGeometry.SFT

open Cell

attribute [local irreducible]
  Geo.asForm Geo.toForm Cell.coh Deligne.extend
  DiffSpace.sections LogFam.space SFT.extractD
attribute [local instance] Cx.ScalarF.comp'

open Classical in
def extractB (X : SchFT K) (s : K →+* ℂ) (i : ℤ) :
    (single X).F s i i →ₗ[ℂ] Form (X.pt (Sp.pt s)) :=
  if h : IsBC s ((single X).periodF s i i) then
    h.lift ((asForm s).comp (X.extractD i))
  else 0

variable [Comparison] (s : K →+* ℂ) {X Y : SchFT K} {i : ℤ}

lemma extractB_periodF (x : (single X).FD i i) :
    X.extractB s i ((single X).periodF s i i x) = asForm s (X.extractD i x) := by
  classical
  rw [extractB, dite_eq_left ((single X).isBC_periodF ..), IsBC.lift_apply, LinearMap.comp_apply]

attribute [local irreducible] extractB

lemma hasDeg_extractB (x : (single X).F s i i) : (X.extractB s i x).HasDeg i := by
  induction x using ((single X).isBC_periodF s i i).induction with
  | smul c y =>
    rw [map_smul, extractB_periodF]
    exact (asForm_deg ..).smul _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

variable [Extraction] [Smooth X.π] [IsQuasiProjective X.π]
  [Smooth Y.π] [IsQuasiProjective Y.π]

lemma closed_extractB (x : (single X).F s i i) :
    Form.d (X.extractB s i x) = 0 := by
  induction x using ((single X).isBC_periodF s i i).induction with
  | smul c y =>
    rw [map_smul, extractB_periodF, map_smul, asForm_closed _ (X.cycle_extractD s y),
      smul_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

lemma integralClass_extractB (x : (single X).F s i i) :
    Form.integralClass i (X.extractB s i x) =
      (restrictSmooth ℂ _).H i (singleB (Sp.pt s) ℂ i X x.val) := by
  induction x using ((single X).isBC_periodF s i i).induction with
  | smul c y =>
    rw [map_smul, Form.integralClass_smul _ (X.closed_extractB ..), extractB_periodF,
      ← restrictSmooth_period_formsD s (X.cycle_extractD s y), X.formsD_extractD s y,
      Submodule.coe_smul_of_tower, periodF_val, map_smul,
      (restrictSmooth_linear ℂ).H_smul]
  | add x y hx hy =>
    rw [map_add, Form.integralClass_add _ (X.closed_extractB s x) (X.closed_extractB s y),
      hx, hy, Submodule.coe_add, map_add, map_add]

lemma injective_extractB : Function.Injective (X.extractB s i) := by
  have hm := drGood_an (Y := X) s
  let : CManifold (X.pt (Sp.pt s)) := hm.1
  let : TopologicalSpace.MetrizableSpace (X.pt (Sp.pt s)) := hm.2
  intro x y e
  apply Subtype.ext
  apply (singleB (Sp.pt s) ℂ i X).injective
  apply (qiso_restrictSmooth ℂ (X.pt (Sp.pt s)) i).1
  rw [← X.integralClass_extractB, ← X.integralClass_extractB, e]

lemma pull_extractB (f : X ⟶ Y) (x : (single Y).F s i i) :
    Form.pullGlobal (f.an (Sp.pt s)) (smoothAtAn _ f) (Y.extractB s i x) =
      X.extractB s i ⟨_, pullB_mem_F (singleMap f) x.prop⟩ := by
  let g : (single Y).F s i i →ₗ[ℂ] (single X).F s i i :=
    (Cell.pullB (Sp.pt s) ℂ i (singleMap f)).restrict (fun _ => pullB_mem_F _)
  change _ = X.extractB s i (g x)
  induction x using ((single Y).isBC_periodF s i i).induction with
  | smul c y =>
    have he : g ((single Y).periodF s i i y) =
        (single X).periodF s i i ⟨_, pullD_mem_FD (singleMap f) y.prop⟩ :=
      Subtype.ext (period_pullD s i (singleMap f) y.val).symm
    rw [map_smul, map_smul, map_smul, map_smul, he, extractB_periodF, extractB_periodF,
      pull_asForm, X.map_extractD s f y]
  | add _ _ hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

lemma ExtendsLog.period_mem_F {y : X.AlgForms.E i} (h : X.ExtendsLog y) :
    (single X).period s i (X.formsD i (X.AlgForms.cl y)) ∈ (single X).F s i i :=
  ((single X).period_mem_F_iff ..).mpr (h.mem_FD (h.cycle s))

lemma ExtendsLog.extractB {y : X.AlgForms.E i} (h : X.ExtendsLog y) :
    X.extractB s i ⟨_, h.period_mem_F s⟩ = asForm s y :=
  (X.extractB_periodF s ⟨_, h.mem_FD (h.cycle s)⟩).trans (congrArg _
    (X.extractD_eq s _ h rfl))

lemma extractB_dlogD (u : Γ(X.X, ⊤)ˣ) :
    X.extractB s 1 ((single X).periodF s 1 1 ⟨X.dlogD u, X.dlogD_mem_FD u⟩) =
      Form.dlog (fun x => x.1.evalΓ u.val) (holOn_evalΓ s u.val).smoothOn
        (fun x _ => (x.1.evalUnit u).ne_zero) := by
  rw [extractB_periodF, X.extractD_dlogD s, asForm_dlog]

end AlgebraicGeometry.SFT
