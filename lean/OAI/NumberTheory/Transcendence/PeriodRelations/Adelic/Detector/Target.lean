module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.BettiCompatibility
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Conjugates
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Reduction
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Columns
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
/-!
# Target class

We want to capture certain packs coming from geometric GSys's generically.
The action extends along ropes, to go between different generic embeddings;
the period jump is precisely one of these transports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open Cell Groups

section

variable {K : Type} [Field K] {s t u : K →+* ℂ}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

variable [Geo.Comparison]

abbrev unitGal (σ : GalC) : ℂˣ →* ℂˣ :=
  Units.map σ.toRingHom.toMonoidHom

lemma Rope.lefschetz_jump [GmPeriodDlog] (σ : GalC) (h : ∀ x, σ (s x) = t x) :
    (Rope.jump σ h).lefschetz =
      tatePeriodUnit * (unitGal σ tatePeriodUnit)⁻¹ := by
  have e : (Gm.frames s).d = (Gm.frames t).d :=
    DFunLike.ext _ _ fun i => by rw [Gm.frames_d,Gm.frames_d]
  rw [Rope.lefschetz,← Gm.frames_b,← Gm.frames_b,Rope.jump_mat _ _ _ _ e,Gm.frames_period,
    Gm.frames_period,inv_inv,map_mul,gl1_map,map_inv,gl1.apply_symm_apply,map_inv]

/-- A system at every embedding together with actions between embeddings. -/
structure Roped (K : Type) [Field K] (m : Type) [DecidableEq m] [Fintype m] where
  sys (s : K →+* ℂ) : GSys s m
  per (s : K →+* ℂ) : GL m ℂ
  on {s t : K →+* ℂ} (r : Rope s t) : GL m ℂ
  nori (s : K →+* ℂ) : IsNori s (sys s)
  self {s : K →+* ℂ} (r : Rope s s) : on r = (sys s).T r.gauge
  jump {s t : K →+* ℂ} (σ : GalC) (h : ∀ x, σ (s x) = t x) :
    on (Rope.jump σ h) = (per t)⁻¹ * glGal σ (per s)
  trans {s t u : K →+* ℂ} (r : Rope s t) (q : Rope t u) :
    on (r.trans q) = on q * on r
  symm {s t : K →+* ℂ} (r : Rope s t) : on r.symm = (on r)⁻¹
  gal {s t : K →+* ℂ} (r : Rope s t) (σ : GalC) : on (r.gal σ) = glGal σ (on r)

namespace Roped

abbrev cell (X : Cell (SchFT K)) (i : ℤ)
    (x : ∀ s, X.Frames s i m) (d : ∀ s t, (x s).d = (x t).d) : Roped K m where
  sys s := X.gsys s i (x s).b
  per s := (x s).period
  on {s t} r := r.mat (x s).b (x t).b
  nori _ := Cell.isNori_gsys ..
  self r := (r.gl_gauge _).symm
  jump σ h := Rope.jump_mat σ h _ _ (d ..)
  trans _ _ := Rope.trans_mat ..
  symm _ := rfl
  gal _ _ := rfl

abbrev unit : Roped K Unit where
  sys _ := .unit ..
  per _ := 1
  on _ := 1
  nori s := (tensorClosed_isNori s).unit
  self _ := rfl
  jump _ _ := by simp
  trans _ _ := by simp
  symm _ := by simp
  gal _ _ := by simp

variable (X : Roped K m) (Y : Roped K n)

abbrev dual : Roped K m where
  sys s := (X.sys s).dual
  per s := glDual (X.per s)
  on r := glDual (X.on r)
  nori s := .dual (X.nori s)
  self r := by rw [X.self]; rfl
  jump _ _ := by rw [X.jump,map_mul,map_inv]; rfl
  trans _ _ := by rw [X.trans,map_mul]
  symm _ := by rw [X.symm,map_inv]
  gal _ _ := by rw [X.gal]; rfl

abbrev sum : Roped K (m ⊕ n) where
  sys s := (X.sys s).sum (Y.sys s)
  per s := glSum (X.per s,Y.per s)
  on r := glSum (X.on r,Y.on r)
  nori s := .sum (X.nori s) (Y.nori s)
  self r := by rw [X.self,Y.self]; rfl
  jump _ _ := by
    rw [X.jump,Y.jump]
    unfold glGal
    rw [map_glSum,← map_inv,← map_mul]; rfl
  trans _ _ := by rw [X.trans,Y.trans, ← map_mul]; rfl
  symm _ := by rw [X.symm,Y.symm, ← map_inv]; rfl
  gal _ _ := by rw [X.gal,Y.gal]; exact (map_glSum ..).symm

lemma nori_tate (s : K →+* ℂ) (i : ℤ) :
    IsNori s ((X.sys s).tateTwist (GSys.tate s) i) :=
  (tensorClosed_isNori s).tateTwist (X.nori s) (GSys.isNori_tate s) i

abbrev tate [GmPeriodDlog] (i : ℤ) : Roped K m where
  sys s := (X.sys s).tateTwist (GSys.tate s) i
  per s := tatePeriodUnit^i • X.per s
  on r := r.lefschetz⁻¹ ^ i • X.on r
  nori s := nori_tate X s i
  self {s} r := by
    have e : gl1 ((GSys.tate s).T r.gauge) = r.lefschetz⁻¹ := by
      apply Units.ext
      rw [GSys.tate_gl1,r.chi_gauge, Units.val_inv_eq_inv_val]
    rw [X.self,RSys.tateTwist_T,e]

  jump _ _ := by
    rw [Rope.lefschetz_jump,X.jump]
    unfold glGal
    rw [gl_smul_inv,gl_map_smul,map_zpow,gl_smul_mul_smul,
      mul_inv,inv_inv,mul_zpow,inv_zpow]
  trans _ _ := by
    rw [X.trans,Rope.lefschetz_trans,mul_inv,mul_zpow,gl_smul_mul_smul]
  symm _ := by rw [X.symm,Rope.lefschetz_symm,gl_smul_inv,← inv_zpow]
  gal r σ := by
    rw [X.gal, show (r.gal σ).lefschetz = unitGal σ r.lefschetz from rfl]
    unfold glGal
    rw [gl_map_smul,map_zpow,map_inv]

end Roped

/-! ## Target -/

open Filter
open scoped Topology

abbrev FieldK := RatFunc qbar
abbrev under (s : FieldK →+* ℂ) : qbar →+* ℂ :=
  s.comp (algebraMap qbar FieldK)
abbrev input (s : FieldK →+* ℂ) := s RatFunc.X

/-- At generic points the pack comes from a geometric roped representation;
the values across embeddings of qbar and parameter extend holomorphically up
to Betti basis on an open. -/
structure Target (A : Base) (P : Pack m) : Prop where
  generic : ∃ X : Roped FieldK m, ∀ s, X.per s = P (under s) (input s)
  patch : ∃ E : Finset qbar, ∀ σ z, A.ordinary σ z →
    ∃ f : ℂ → GL m ℂ, (∀ j k, AnalyticAt ℂ (fun w => (f w).val j k) z) ∧
      ∀ᶠ w in 𝓝 z, ∀ τ : qbar →+* ℂ, Set.EqOn τ σ E → SameBetti (P τ w) (f w)

variable {A : Base} {P : Pack m}

lemma Target.unit : Target A triv where
  generic := ⟨Roped.unit,fun _ => rfl⟩
  patch := ⟨∅,fun _ _ _ => ⟨fun _ => 1,fun _ _ => analyticAt_const,
    .of_forall fun _ _ _ => SameBetti.refl _⟩⟩

lemma Target.plus (h : Target A P) : Target A (plus P) where
  generic := by
    obtain ⟨X,hX⟩ := h.generic
    refine ⟨X.sum .unit, fun s => ?_⟩
    change glSum (X.per s,_) = _
    rw [hX]; rfl
  patch := by
    obtain ⟨E,h⟩ := h.patch
    refine ⟨E, fun σ z hz => ?_⟩
    obtain ⟨f,hf,e⟩ := h σ z hz
    refine ⟨fun w => glSum (f w, 1),?_,e.mono fun _ ew _ h => (ew _ h).sum (.refl _)⟩
    rintro (_ | _) (_ | _)
    · exact hf _ _
    all_goals exact analyticAt_const

lemma Target.dual (h : Target A P) : Target A P.dual where
  generic := by
    obtain ⟨X,hX⟩ := h.generic
    exact ⟨X.dual, fun s => congrArg glDual (hX s)⟩
  patch := by
    obtain ⟨E,h⟩ := h.patch
    refine ⟨E, fun σ z hz => ?_⟩
    obtain ⟨f,hf,e⟩ := h σ z hz
    exact ⟨fun w => glDual (f w),fun _ _ => analyticAt_GL_inv f hf _ _, e.mono fun _ ew _ h => (ew _ h).dual⟩

lemma target_generic [GmPeriodDlog] (h : P.Generic A.D) : Target A P where
  generic := by
    obtain ⟨X,d,e,-,-,h⟩ := h.origin
    choose r hr eq using h
    refine ⟨(Roped.cell _ _ r (by intros; rw [hr,hr])).tate d, fun s => Units.ext ?_⟩
    change (tatePeriodUnit^(d:ℤ) • (r s).period).val = _
    rw [gl_smul_val,zpow_natCast, Units.val_pow_eq_pow_val]
    exact (eq s).symm
  patch := by
    obtain ⟨E,he⟩ := h.finite
    refine ⟨E, fun σ z hz => ?_⟩
    obtain ⟨f,hf,q⟩ := h.analytic σ z (by rwa [Polynomial.eval_map])
    refine ⟨f,hf,?_⟩
    filter_upwards [q,(A.open_ordinary σ).mem_nhds hz] with w eq hw τ hτ
    exact (he σ τ (fun _ hx => (hτ hx).symm) w (by rwa [Polynomial.eval_map])).symm.trans eq

end

def TargetRule : Prop :=
  ∀ [Geo.Comparison] {m : Type} [DecidableEq m] [Fintype m]
    (A : Base) (P : Pack m), Target A P → Wide P

theorem Primitives.of_hypotheses [Geo.Comparison] [GmPeriodDlog]
    (tr : TargetRule) : Primitives :=
  ⟨tr ⟨1, one_ne_zero⟩ _ Target.unit.plus, fun _ _ _ D _ h =>
    let g := target_generic (A:=⟨D,h.ne_zero⟩) h
    ⟨tr _ _ g.plus,tr _ _ g.dual.plus⟩⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
