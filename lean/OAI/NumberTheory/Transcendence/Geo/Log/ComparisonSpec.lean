module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec

/-!
# Comparison on good pairs

`Geo.LogComparison` assembly node.

* Algebraic log to ordinary algebraic on the open, in
  characteristic zero, is a quasi-isomorphism.
* Algebraic log to analytic log at an embedding compares after
  extending scalars, also with any form-degree cutoff.
* The algebraic log cohomology commutes with base field extension,
  also with any cutoff.

This node covers the `LogOpen` (algebraic) arrow, **not**
the `LogHolOpen` (analytic) arrow, the latter treated separately.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo

open Analytic DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget

attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

class LogComparison : Prop where
  qiso (K : Type) [Field K] [CharZero K] : (LogOpen K).Qiso
  hbc {F : Theory} (hF : IsDR F) {K : Type} [Field K] (σ : K →+* ℂ) :
    (logsToHol F σ).HBC σ
  base {F : Theory} (hF : IsDR F) {K L : Type} [Field K] [Field L] (σ : K →+* L) :
    (logsBase F σ).HBC σ

variable [LogComparison]
variable {K L : Type} [Field K] [Field L]

lemma LogOpen_qiso [CharZero K] : (LogOpen K).Qiso := LogComparison.qiso K

lemma LogtoHol_hbc (σ : K →+* ℂ) : (LogtoHol σ).HBC σ := LogComparison.hbc .all σ

lemma LogBase_hbc (σ : K →+* L) : (LogBase σ).HBC σ := LogComparison.base .all σ

/-- At the open in a good pair: comparison in any form-degree cutoff,
provided both vertical restriction maps are quasi-isomorphisms in
that cutoff (e.g. the boundary is empty). -/
lemma comparePlotted_hbc_of_logs {F : Theory} (hF : IsDR F)
    (σ : K →+* ℂ) (X : SNC K)
    (ha : ((logsOpen F K).app (.op X)).Qiso)
    (hb : ((logHolOpen F σ).app (.op X)).Qiso) :
    ((comparePlotted F σ).app (.op X.U)).HBC σ :=
  (LogComparison.hbc hF σ (.op X)).of_square
    (comparePlotted_semi F σ (.op X.U)) (logsOpen_linear F _) (logHolOpen_linear F σ _) ha hb
    (congrArg (fun u => Cx.NatX.app u (.op X)) (logsToHol_open F σ))

lemma NtoHol_hbc_of_LogHolOpen (σ : K →+* ℂ) (X : SNC K)
    (h : ((LogHolOpen σ).app (.op X)).Qiso) :
    ((NtoHol σ).app (.op X.U)).HBC σ :=
  letI : CharZero K := ⟨fun _ _ e => Nat.cast_injective (R := ℂ)
    (by simpa using congrArg σ e)⟩
  comparePlotted_hbc_of_logs .all σ X (LogOpen_qiso _) h

lemma comparePlotted_hbc_projective {F : Theory} (hF : IsDR F)
    (σ : K →+* ℂ) (X : SchFT K) [Smooth X.π] [IsProjective X.π] :
    ((comparePlotted F σ).app (.op X)).HBC σ :=
  comparePlotted_hbc_of_logs hF σ (SnPair.compact X)
    (logsOpen_qiso_of_isIso F _) (logHolOpen_qiso_of_isIso F σ _)

end OAI.NumberTheory.Transcendence.Geo
