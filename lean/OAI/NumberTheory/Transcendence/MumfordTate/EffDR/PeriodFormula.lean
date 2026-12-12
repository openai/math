module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.SA.NashScheme
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Geo.Betti.UCT
import OAI.NumberTheory.Transcendence.Geo.Betti.Admission
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Certifying periods by integration

Given a de Rham class on a cell, and a desired coordinate in a given
rational Betti basis, suppose:

* We represent the class by pulling to a smooth cell and giving global
  forms there, the pullback being injective on cohomology.
* The base field embeds to algebraic numbers under our complex embedding.

We can evaluate that period coordinate by integrating the forms over
a cycle of overconvergent semialgebraic simplices (no real parameters).
We can test the appropriateness of the cycle purely on rational Betti
cohomology.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Cell.PeriodFormula

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local irreducible] Geo.toForm

open Betti Analytic Module Simplicial

variable {K : Type} [Field K]
  (A : Cell (SchFT K)) (σ : K →+* ℂ) (n : ℤ)

abbrev singDiag := singDiagram (SFT.anFunctor (Sp.pt σ))
abbrev nashDiag := nashAn ∅ (Sp.pt σ) ⋙ Test.simplices

/-- Generator for integration. A Nash simplex in one of the vertex spaces. -/
abbrev Gen := SS.CellGen A (nashDiag σ) n

abbrev full := SS.cellFrame A (singDiag σ)
abbrev nash := SS.cellFrame A (nashDiag σ)

def forget : nashDiag σ ⟶ singDiag σ :=
  Functor.whiskerLeft _ (Functor.whiskerRight Test.unit Test.simplices)

def smooth : nashDiag σ ⟶ smoothSingDiagram (SFT.anPlotFunctor (Sp.pt σ)) where
  app _ :=
    { app := fun _ => ↾fun s => ⟨s.val, s.property.smooth⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

def nashFrameIn : nash A σ ⟶ full A σ :=
  SS.cellNat A (forget σ)

variable {A σ n}

/-- The corresponding ordinary chain. -/
def chain (c : Gen A σ n →₀ ℚ) :=
  (nashFrameIn A σ).push c

lemma chain_eq (c : Gen A σ n →₀ ℚ) :
    chain c = Finsupp.mapDomain (SS.CellGen.map (forget σ)) c :=
  SS.cellNat_push _ _

lemma isCycle_chain (c : Gen A σ n →₀ ℚ) :
    (full A σ).IsCycle (chain c) ↔ (nash A σ).IsCycle c := by
  unfold chain Frame.IsCycle
  rw [Frame.Hom.boundary_push]
  apply map_eq_zero_iff
  exact SS.cellNat_push_injective (forget σ) fun _ _ => Subtype.val_injective

variable {X : Cell (SchFT K)} {ι : Type*}

/-- Chain criterion: evaluates on pullbacks as the desired coordinate. -/
def Valid (f : A ⟶ X) (b : Basis ι ℚ (X.HB (Sp.pt σ) ℚ n)) (j : ι)
    (c : Gen A σ n →₀ ℚ) : Prop :=
  (full A σ).IsCycle (chain c) ∧
  ∀ k, (full A σ).cycleEval AddMonoidHom.smul.flip (chain c)
    (pullB (Sp.pt σ) ℚ n f (b k)) = b.repr (b k) j

lemma restriction_qiso (hσ : SA.Const ∅ (Sp.pt σ))
    (hs : ∀ i, Smooth (A.X i).π) :
    ((nashFrameIn A σ).pull ℚ).Qiso :=
  A.qiso_cohNat (f := SS.viaPull ℚ (forget σ))
    (fun i => (nashAn_good hσ (A.X i) (hs i)).qiso_incl)

lemma exists_valid [HBFinite] (hσ : SA.Const ∅ (Sp.pt σ))
    (hs : ∀ i, Smooth (A.X i).π)
    (f : A ⟶ X) (hf : Function.Injective (pullB (Sp.pt σ) ℚ n f))
    (b : Basis ι ℚ (X.HB (Sp.pt σ) ℚ n)) (j : ι) :
    ∃ c, Valid f b j c := by
  obtain ⟨c,hc,l⟩ := (nash A σ).exists_cycleEval_on ℚ
    ((((nashFrameIn A σ).pull ℚ).HLinear ((nashFrameIn A σ).pull_linear ℚ) n).comp
      (pullB (Sp.pt σ) ℚ n f))
    ((restriction_qiso hσ hs n).1.comp hf) (b.coord j)
  refine ⟨c,(isCycle_chain c).mpr hc,fun k => ?_⟩
  rw [chain, Frame.cycleEval_push _ _ hc]
  exact l (b k)

variable {f : A ⟶ X} {b : Basis ι ℚ (X.HB (Sp.pt σ) ℚ n)} {j : ι} {c : Gen A σ n →₀ ℚ}

lemma Valid.eval [HBFinite] (hc : Valid f b j c) (x : X.HB (Sp.pt σ) ℂ n) :
    (X.castBasis (Sp.pt σ) n ℚ ℂ b).repr x j =
      (full A σ).cycleEval AddMonoidHom.smul.flip (chain c) (pullB (Sp.pt σ) ℂ n f x) := by
  let E : A.HB (Sp.pt σ) ℂ n →ₗ[ℂ] ℂ :=
    { (full A σ).cycleEval AddMonoidHom.smul.flip (chain c) with
      map_smul' := fun _ _ => (full A σ).cycleEval_smul_left _
        (fun (z : ℂ) a q => smul_comm q z a) _ _ hc.1 }
  suffices (X.castBasis (Sp.pt σ) n ℚ ℂ b).coord j = E.comp (pullB (Sp.pt σ) ℂ n f) from
    DFunLike.congr_fun this x
  refine (X.castBasis (Sp.pt σ) n ℚ ℂ b).ext fun k => ?_
  rw [castBasis_apply, Basis.coord_apply, castBasis_repr, ← hc.2, LinearMap.comp_apply,
    castB_apply, pullB, ← postS_pullS]
  exact ((full A σ).cycleEval_post ℚ (Algebra.linearMap ℚ ℂ) hc.1 _).symm

/-- Integration on overconvergent simplices. -/
def integrate (A : Cell (SchFT K)) (σ : K →+* ℂ) :
    A.coh (NΓ K) ⟶ₖ (nash A σ).cochain ℂ :=
  (A.cohNat (SS.viaPull ℂ (smooth σ))).comp
    (A.cohNat ((viaIntegration (SFT.anPlotFunctor (Sp.pt σ))).comp (toForm σ)))

/-- The integral on one generator. -/
def term (z : (A.coh (NΓ K)).E n) (g : Gen A σ n) : ℂ :=
  Form.integrate (⟨g.s.val, g.s.property.smooth⟩ :
    smoothSing ((A.X g.i).pt (Sp.pt σ)) _⦋g.q⦌) (asForm σ (z.val g.i g.q))

lemma eval_integrate (z : (A.coh (NΓ K)).E n) (g : Gen A σ n) :
    (nash A σ).eval ((integrate A σ).f n z) g = term z g := rfl

set_option backward.isDefEq.respectTransparency false in
lemma integrate_class [Comparison] (hs : ∀ i, Smooth (A.X i).π)
    (x : (A.coh (NΓ K)).H n) :
    ((nashFrameIn A σ).pull ℂ).H n (A.period σ n (A.fromForms n x)) =
      (integrate A σ).H n x := by
  rw [integrate, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    ← A.viaRestrictSmooth_period_fromForms σ hs,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← cohNat_comp, viaRestrictSmooth, ← SS.viaPull_comp]
  rfl

theorem Valid.formula [Comparison] (hc : Valid f b j c)
    (hs : ∀ i, Smooth (A.X i).π)
    (x : X.HD n) {z : (A.coh (NΓ K)).E n} (hz : (A.coh (NΓ K)).Cycle z)
    (he : pullD n f x = A.fromForms n ((A.coh (NΓ K)).cl z)) :
    (X.castBasis (Sp.pt σ) n ℚ ℂ b).repr (X.period σ n x) j =
      ∑ g ∈ c.support, (c g : ℂ) * term z g := by
  have hc' := (isCycle_chain c).mp hc.1
  rw [hc.eval, ← period_pullD, he, chain, Frame.cycleEval_push _ _ hc',
    integrate_class hs, Cx.Hom.H_cl _ hz, Frame.cycleEval_cl _ _ hc' (hz.map _)]
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Frame.pair_single, eval_integrate]
  exact Rat.smul_def ..

end OAI.NumberTheory.Transcendence.Cell.PeriodFormula
