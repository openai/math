module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
import OAI.NumberTheory.Transcendence.LinearAlgebra.BCCancel
import OAI.NumberTheory.Transcendence.Geo.Along.HBC
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Fundamental comparison properties

* `Geo.DRComparison` (assembly node) records that algebraic de Rham agrees
  with naive cohomology on smooth schemes, and similarly for the
  holomorphic analogue; that the latter computes sheaf cohomology of
  constants; and that the canonical map between them induces isomorphisms
  in cohomology after extending scalars.
* Consequences for arbitrary field extensions and cells.

Here and elsewhere, for statements purely about algebraic de Rham,
we often require that base fields admit an embedding into ℂ by including
a (possibly unused) parameter `s` or `t`. The definitions themselves are
independent of such choices.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.compareMap
  Geo.toHol Geo.Nunit
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {K L : Type} [Field K] [Field L]

namespace Geo

class DRComparison : Prop where
  alg {K : Type} [Field K] (_ : K →+* ℂ) (X : SchFT K)
    [Smooth X.π] : ((dRunit K).app (op X)).Qiso
  hol {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K)
    [Smooth X.π] : ((holUnit s).app (op X)).Qiso
  via {K : Type} [Field K] (s : K →+* ℂ) : (holVia s).Qiso
  realize {K : Type} [Field K] (s : K →+* ℂ) : (holRealize s).HBC s


private lemma cancel_hbc {R U V : Type*} [CommRing R] [Field U] [Field V]
    {σ : R →+* U} {τ : U →+* V}
    {X : Cx} {Y : Cx} {Z : Cx} [X.Scalar R] [Y.Scalar U] [Z.Scalar V]
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}
    (hg : g.HBC τ) (hf : f.Semilinear σ) (h : (g.comp f).HBC (τ.comp σ)) :
    f.HBC σ where
  semi := hf
  isBC i := by
    have k := h.isBC i
    rw [Cx.Hom.comp_H] at k
    exact (hg.isBC i).cancel_left (f.HSemilinear hf i) k

variable [DRComparison]

lemma qiso_dRunit (s : K →+* ℂ) (X : SchFT K) [Smooth X.π] :
    ((dRunit K).app (op X)).Qiso :=
  DRComparison.alg s X

lemma qiso_holUnit (s : K →+* ℂ) (X : SchFT K) [Smooth X.π] :
    ((holUnit s).app (op X)).Qiso :=
  DRComparison.hol s X

lemma qiso_holVia (s : K →+* ℂ) : (holVia s).Qiso :=
  DRComparison.via s

lemma hbc_holRealize (s : K →+* ℂ) : (holRealize s).HBC s :=
  DRComparison.realize s


lemma qiso_toHol (s : K →+* ℂ) (X : SchFT K) [Smooth X.π] :
    ((toHol s).app (op X)).Qiso :=
  (qiso_holUnit s X).cancel_left (qiso_holVia s (op X))

lemma hbc_NtoHol (s : K →+* ℂ) (X : SchFT K) [Smooth X.π] :
    ((NtoHol s).app (op X)).HBC s := by
  refine cancel_hbc ((qiso_holUnit s X).hbc_id (holUnit_linear s _))
    (NtoHol_semi s _) ?_
  have e := congrArg (fun a => Cx.NatX.app a (op X)) (holRealize_unit s)
  simp only [Cx.NatX.comp_app] at e
  rw [← e]
  exact (hbc_holRealize s _).comp ((qiso_dRunit s X).hbc_id (dRunit_linear _))

lemma qiso_holExtBase (s : K →+* ℂ) (t : L →+* ℂ) (σ : K →+* L) (h : t.comp σ = s) :
    (holExtBase s t σ h).Qiso := by
  intro ⟨X⟩
  apply (qiso_holVia s (op X)).cancel_right
  rw [holVia_base]
  refine (qiso_holVia t _).comp ?_
  exact Cx.iso_qiso (asIso ((Betti.sheafTheory ℂ).map
    ((SFT.anBC _ (hol_pt_comp h)).app X).op))


lemma hbc_dRbase (t : L →+* ℂ) (σ : K →+* L) : (dRbase σ).HBC σ := by
  intro ⟨X⟩
  refine cancel_hbc (hbc_holRealize t (op (X.baseChange (Sp.map σ)))) (dRbase_semi σ _) ?_
  have e := congrArg (fun a => Cx.NatX.app a (op X)) (holRealize_base _ t σ rfl)
  simp only [Cx.NatX.comp_app, Cx.NatX.whisker_app] at e
  refine Eq.mp (congrArg (fun u => Cx.Hom.HBC u (t.comp σ)) e) ?_
  exact ((qiso_holExtBase _ t σ rfl _).hbc_id
    (holExtBase_linear _ t σ rfl _)).comp (hbc_holRealize _ _)

end Geo


private lemma flat (σ : K →+* L) : σ.Flat := by
  let := σ.toAlgebra
  exact inferInstanceAs (Module.Flat K L)

namespace Cell
open Geo

variable [DRComparison]

lemma qiso_cohNat_dRunit (X : Cell (SchFT K)) (s : K →+* ℂ) (h : ∀ a, Smooth (X.X a).π) :
    (X.cohNat (dRunit K)).Qiso :=
  X.qiso_cohNat fun _ => qiso_dRunit s _

lemma fromN_bijective (X : Cell (SchFT K)) (s : K →+* ℂ) (h : ∀ a, Smooth (X.X a).π) (i : ℤ) :
    Function.Bijective (X.fromN i) :=
  X.qiso_cohNat_dRunit s h i

lemma Along.IsCart.isBC_pullD {σ : K →+* L} {X : Cell (SchFT K)} {Y : Cell (SchFT L)}
    {f : Along Y X (Sp.map σ)} (hf : f.IsCart) (t : L →+* ℂ) (i : ℤ) :
    IsBC σ (f.pullD i) :=
  (hf.hbc_pull (dRbase σ) (flat σ) (fun _ => hbc_dRbase t σ _)).isBC i

lemma isBC_bcD (X : Cell (SchFT K)) (t : L →+* ℂ) (σ : K →+* L) (i : ℤ) :
    IsBC σ ((X.bc (Sp.map σ)).pullD i) :=
  (X.isCart_bc _).isBC_pullD t i


variable (X : Cell (SchFT K)) (s : K →+* ℂ)

lemma hbc_cohNat_holRealize : (X.cohNat (holRealize s)).HBC s :=
  (hbc_holRealize s).cohNat X (flat s)

lemma qiso_cohNat_holVia : (X.cohNat (holVia s)).Qiso :=
  X.qiso_cohNat fun _ => qiso_holVia s _

lemma qiso_cohNat_holUnit (h : ∀ a, Smooth (X.X a).π) :
    (X.cohNat (holUnit s)).Qiso :=
  X.qiso_cohNat fun _ => qiso_holUnit s _

lemma hbc_cohNat_NtoHol (h : ∀ a, Smooth (X.X a).π) :
    (X.cohNat (NtoHol s)).HBC s :=
  X.hbc_cohNat _ (flat s) fun _ => hbc_NtoHol s _

lemma qiso_cohNat_toHol (h : ∀ a, Smooth (X.X a).π) :
    (X.cohNat (toHol s)).Qiso :=
  X.qiso_cohNat fun _ => qiso_toHol s _

end Cell
end OAI.NumberTheory.Transcendence
