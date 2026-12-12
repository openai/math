module

public import OAI.NumberTheory.Transcendence.Lefschetz.HS
public import OAI.NumberTheory.Transcendence.Lefschetz.Space
public import OAI.NumberTheory.Transcendence.Lefschetz.Collapse
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! # Monodromy by probes

Singular cohomology transport in a family via restrictions from the
family over an interval.

We generalize in a few directions:
* Families of cells (diagrams), not just single spaces.
* We study monodromy over some `U` mapped into the base by `s`.
  We don't need to be in a good geometric situation everywhere.
* We axiomatize a very weak topological input: cohomology over
  certain contractible probes restricting isomorphically to fibres.
  This lets us leverage naturality of constructions (no need to
  check coherence of chosen homotopies).
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Cell
open Betti Betti.SpaceOver

variable {C : Type*} [Category* C]
  {B U V T T' : Type} [TopologicalSpace B] [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace T] [TopologicalSpace T']
  (X : Cell C) {Y : Cell C} (D : C ⥤ SpaceOver B)

section
variable (R : Type) [Ring R] (i : ℤ)

/-- Restriction from a probe to a fibre. -/
def evS (e : C(T, B)) (t : T) {b : B} (ht : e t = b) :
    X.HS (D ⋙ probe e) R i →ₗ[R] X.HS (D ⋙ fiber b) R i :=
  X.natS R i (whiskerLeft D (SpaceOver.ev e t ht))

lemma evS_def (e : C(T, B)) (t : T) {b : B} (ht : e t = b) :
    X.evS D R i e t ht = X.natS R i (whiskerLeft D (SpaceOver.ev e t ht)) := rfl

lemma evS_congr (e : C(T, B)) {t t' : T} {b : B}
    (ht : e t = b) (ht' : e t' = b) (h : t = t') :
    X.evS D R i e t ht = X.evS D R i e t' ht' := by cases h; rfl

lemma evS_map (e : C(T, B)) (e' : C(T', B)) (f : C(T, T')) (hf)
    (t : T) {b : B} (ht : e t = b) (x : X.HS (D ⋙ probe e') R i) :
    X.evS D R i e t ht (X.natS R i (whiskerLeft D (probeMap e e' f hf)) x) =
      X.evS D R i e' (f t) ((hf t).trans ht) x := by
  rw [evS_def, ← natS_comp_apply]; rfl

lemma evS_total (e : C(T, B)) (t : T) {b : B} (ht : e t = b)
    (x : X.HS (D ⋙ SpaceOver.forget B) R i) :
    X.evS D R i e t ht (X.natS R i (whiskerLeft D (probeFst e)) x) =
      X.natS R i (whiskerLeft D (fiberVal b)) x := by
  rw [evS_def, ← natS_comp_apply]; rfl

lemma evS_onSet (e : C(T, B)) {s : Set B} (he : ∀ t, e t ∈ s)
    (t : T) {b : B} (ht : e t = b) (x : X.HS (D ⋙ onSet s) R i) :
    X.evS D R i e t ht (X.natS R i (whiskerLeft D (probeOnSet e he)) x) =
      X.natS R i (whiskerLeft D (fiberOnSet b (ht ▸ he t))) x := by
  rw [evS_def, ← natS_comp_apply]; rfl

end

/-- Stiffness on `s`: fibre cohomology is computed over any compact Hausdorff probe
through `s` whose domain strongly deformation retracts onto the chosen point. -/
structure Stiff (s : C(U, B)) : Prop where
  bijective (R : Type) [Ring R] (i : ℤ)
      {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
      (f : C(T, U)) (t : T) (h : Collapses t) {b : B} (ht : s (f t) = b) :
      Function.Bijective (X.evS D R i (s.comp f) t ht)

namespace Stiff

variable {X D} {s : C(U, B)}

variable (h : X.Stiff D s) (R : Type) [Ring R] (i : ℤ)
  {u v w : U}
include h

lemma comp (g : C(V, U)) : X.Stiff D (s.comp g) where
  bijective A _ j _ _ _ _ f t ht _ e := h.bijective A j (g.comp f) t ht e

def evEquiv [CompactSpace T] [T2Space T]
    (f : C(T, U)) (t : T) (ht : Collapses t) {b : B} (e : s (f t) = b) :
    X.HS (D ⋙ probe (s.comp f)) R i ≃ₗ[R] X.HS (D ⋙ fiber b) R i :=
  .ofBijective _ (h.bijective R i f t ht e)

@[simp] lemma evEquiv_apply [CompactSpace T] [T2Space T]
    (f : C(T, U)) (t : T) (ht : Collapses t) {b : B} (e : s (f t) = b) (x) :
    h.evEquiv R i f t ht e x = X.evS D R i (s.comp f) t e x := rfl

/-- Transport along an actual path via its probe. -/
def trPath (p : Path u v) :
    X.HS (D ⋙ fiber (s u)) R i ≃ₗ[R] X.HS (D ⋙ fiber (s v)) R i :=
  (h.evEquiv R i p.toContinuousMap 0 (.interval _) (congrArg s p.source)).symm.trans
    (h.evEquiv R i p.toContinuousMap 1 (.interval _) (congrArg s p.target))

lemma trPath_path (p : Path u v) (x) :
    h.trPath R i p
      (X.evS D R i (s.comp p.toContinuousMap) 0 (congrArg s p.source) x) =
      X.evS D R i (s.comp p.toContinuousMap) 1 (congrArg s p.target) x := by
  rw [trPath, LinearEquiv.trans_apply,
    ← h.evEquiv_apply _ _ _ _ (.interval _), LinearEquiv.symm_apply_apply]; rfl

lemma trPath_exists (p : Path u v) (x : X.HS (D ⋙ fiber (s u)) R i) :
    ∃ y, X.evS D R i (s.comp p.toContinuousMap) 0 (congrArg s p.source) y = x ∧
      X.evS D R i (s.comp p.toContinuousMap) 1 (congrArg s p.target) y =
      h.trPath R i p x := by
  obtain ⟨y, rfl⟩ := (h.bijective R i p.toContinuousMap 0 (.interval _) (congrArg s p.source)).2 x
  exact ⟨y, rfl, (h.trPath_path ..).symm⟩

/-- Compute transport in any probe: if `s` maps the path pointwise to the probe
composed with a path in its domain, the probe evaluations are related via transport. -/
lemma trPath_ev (p : Path u v) (e : C(T, B)) (f : C(I, T))
    (hf : ∀ t, e (f t) = s (p t)) (x : X.HS (D ⋙ probe e) R i) :
    h.trPath R i p (X.evS D R i e (f 0) ((hf 0).trans (congrArg s p.source)) x) =
      X.evS D R i e (f 1) ((hf 1).trans (congrArg s p.target)) x := by
  have H := h.trPath_path R i p
    (X.natS R i (whiskerLeft D (probeMap (s.comp p.toContinuousMap) e f hf)) x)
  rwa [evS_map, evS_map] at H

/-- Version with specified endpoints. -/
lemma trPath_ev' (p : Path u v) (e : C(T, B)) (f : C(I, T))
    (hf : ∀ t, e (f t) = s (p t)) {t₀ t₁ : T} (h₀ : f 0 = t₀) (h₁ : f 1 = t₁)
    {e₀ : e t₀ = s u} {e₁ : e t₁ = s v} (x : X.HS (D ⋙ probe e) R i) :
    h.trPath R i p (X.evS D R i e t₀ e₀ x) = X.evS D R i e t₁ e₁ x := by
  subst t₀ t₁
  exact h.trPath_ev R i p e f hf x

@[simp] lemma trPath_refl :
    h.trPath R i (Path.refl u) = .refl _ _ := by
  ext x
  obtain ⟨y, rfl, -⟩ := h.trPath_exists R i (Path.refl u) x
  exact h.trPath_ev R i (Path.refl u) _ (ContinuousMap.const I (0 : I)) (fun _ ↦ rfl) y

lemma trPath_homotopic {p q : Path u v} (hq : p.Homotopic q) :
    h.trPath R i p = h.trPath R i q := by
  obtain ⟨F⟩ := hq
  let f : C(I × I, U) := ⟨_, F.continuous⟩
  let e := s.comp f
  have h₀ (t) : e (t, 0) = s u := congrArg s (F.source t)
  have h₁ (t) : e (t, 1) = s v := congrArg s (F.target t)
  ext x
  obtain ⟨y, rfl⟩ := (h.bijective R i f (0, 0)
    (.prod (.interval _) (.interval _)) (h₀ 0)).2 x
  let a (t) := X.evS D R i e (t, 0) (h₀ t) y
  let b (t) := X.evS D R i e (t, 1) (h₁ t) y
  let side (t : I) : C(I, I × I) := ⟨_, continuous_id.prodMk (continuous_const (y := t))⟩
  have ha : a 0 = a 1 := by
    have H := h.trPath_ev R i (Path.refl u) e (side 0) h₀ y
    rw [trPath_refl] at H; exact H
  have hb : b 0 = b 1 := by
    have H := h.trPath_ev R i (Path.refl v) e (side 1) h₁ y
    rw [trPath_refl] at H; exact H
  have hh (t : I) : h.trPath R i (F.eval t) (a t) = b t :=
    h.trPath_ev R i _ e ⟨fun r ↦ (t, r), continuous_const.prodMk continuous_id⟩ (fun _ ↦ rfl) y
  change h.trPath R i p (a 0) = h.trPath R i q (a 0)
  calc
    _ = b 0 := by simpa using hh 0
    _ = b 1 := hb
    _ = _ := by rw [ha]; simpa using (hh 1).symm

lemma trPath_trans (p : Path u v) (q : Path v w) :
    h.trPath R i (p.trans q) = (h.trPath R i p).trans (h.trPath R i q) := by
  let l : C(I, I) := ⟨fun t ↦ ⟨t.val / 2, by
    constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
  let r : C(I, I) := ⟨fun t ↦ ⟨(1 + t.val) / 2, by
    constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩
  let e := s.comp (p.trans q).toContinuousMap
  have hl (t) : e (l t) = s (p t) := by
    change s ((p.trans q) ⟨_, (l t).property⟩) = _
    rw [← Path.extend_apply, Path.extend_trans_of_le_half,
      show 2 * (l t).val = t.val from mul_div_cancel₀ _ (by norm_num),
      Path.extend_apply _ t.property]
    exact div_le_div_of_nonneg_right t.property.2 (by norm_num)
  have hr (t) : e (r t) = s (q t) := by
    change s ((p.trans q) ⟨_, (r t).property⟩) = _
    rw [← Path.extend_apply, Path.extend_trans_of_half_le,
      show 2 * (r t).val - 1 = t.val by dsimp [r]; ring,
      Path.extend_apply _ t.property]
    dsimp [r]; linarith [t.property.1]
  ext x
  obtain ⟨y, rfl, hy⟩ := h.trPath_exists R i (p.trans q) x
  have hm : e (l 1) = s v := (hl 1).trans (congrArg s p.target)
  rw [← hy, LinearEquiv.trans_apply,
    h.trPath_ev' R i p _ l hl (show l 0 = 0 by ext; simp [l]) rfl (e₁ := hm)]
  exact (h.trPath_ev' R i q e r hr (show r 0 = l 1 by ext; simp [r, l])
    (show r 1 = 1 by ext; norm_num [r]) y).symm

/-- Transport along a homotopy class (positive direction). -/
def tr (p : Path.Homotopic.Quotient u v) :
    X.HS (D ⋙ fiber (s u)) R i ≃ₗ[R] X.HS (D ⋙ fiber (s v)) R i :=
  Quotient.lift (h.trPath R i) (fun _ _ hp ↦ h.trPath_homotopic R i hp) p

lemma tr_mk (p : Path u v) :
    h.tr R i (.mk p) = h.trPath R i p := rfl

@[simp] lemma tr_refl : h.tr R i (.refl u) = .refl .. :=
  h.trPath_refl R i

@[simp] lemma tr_trans (p : Path.Homotopic.Quotient u v)
    (q : Path.Homotopic.Quotient v w) :
    h.tr R i (p.trans q) = (h.tr R i p).trans (h.tr R i q) := by
  induction p; induction q; exact h.trPath_trans R i ..

@[simp] lemma tr_symm (p : Path.Homotopic.Quotient u v) :
    h.tr R i p.symm = (h.tr R i p).symm := by
  ext x
  apply (h.tr R i p).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, ← tr_trans,
    p.symm_trans, tr_refl]; rfl

lemma tr_trans_apply (p : Path.Homotopic.Quotient u v)
    (q : Path.Homotopic.Quotient v w) (x) :
    h.tr R i (p.trans q) x = h.tr R i q (h.tr R i p x) := by rw [tr_trans]; rfl

lemma tr_path (p : Path u v) (x) :
    h.tr R i (.mk p) (X.evS D R i (s.comp p.toContinuousMap) 0 (congrArg s p.source) x) =
      X.evS D R i (s.comp p.toContinuousMap) 1 (congrArg s p.target) x :=
  h.trPath_path R i p x

lemma tr_ev (p : Path u v) (e : C(T, B)) (q : C(I, T))
    (hq : ∀ t, e (q t) = s (p t)) {t₀ t₁ : T} (h₀ : q 0 = t₀) (h₁ : q 1 = t₁)
    {e₀ : e t₀ = s u} {e₁ : e t₁ = s v} (x : X.HS (D ⋙ probe e) R i) :
    h.tr R i (.mk p) (X.evS D R i e t₀ e₀ x) = X.evS D R i e t₁ e₁ x :=
  h.trPath_ev' R i p e q hq h₀ h₁ x

lemma tr_map_ev (f : C(T, U)) {t₀ t₁ : T} (q : Path.Homotopic.Quotient t₀ t₁)
    (x : X.HS (D ⋙ probe (s.comp f)) R i) :
    h.tr R i (q.map f) (X.evS D R i (s.comp f) t₀ rfl x) =
      X.evS D R i (s.comp f) t₁ rfl x := by
  induction q with | mk q =>
    exact h.tr_ev R i (q.map f.continuous) (s.comp f) q.toContinuousMap
      (fun _ ↦ rfl) q.source q.target x

lemma tr_map (g : C(V, U)) {a b : V} (p : Path.Homotopic.Quotient a b) :
    h.tr R i (p.map g) = (h.comp g).tr R i p := by
  induction p; rfl

lemma tr_total (p : Path.Homotopic.Quotient u v)
    (x : X.HS (D ⋙ SpaceOver.forget B) R i) :
    h.tr R i p (X.natS R i (whiskerLeft D (fiberVal (s u))) x) =
      X.natS R i (whiskerLeft D (fiberVal (s v))) x := by
  induction p with | mk p =>
    have H := h.tr_path R i p
      (X.natS R i (whiskerLeft D (probeFst (s.comp p.toContinuousMap))) x)
    rwa [evS_total, evS_total] at H

lemma tr_onSet (p : Path u v) {a : Set B} (hp : ∀ t, s (p t) ∈ a)
    (x : X.HS (D ⋙ onSet a) R i) :
    h.tr R i (.mk p) (X.natS R i (whiskerLeft D (fiberOnSet (s u) (p.source ▸ hp 0))) x) =
      X.natS R i (whiskerLeft D (fiberOnSet (s v) (p.target ▸ hp 1))) x := by
  have H := h.tr_path R i p
    (X.natS R i (whiskerLeft D (probeOnSet (s.comp p.toContinuousMap) hp)) x)
  rwa [evS_onSet, evS_onSet] at H

lemma pullS_tr (hY : Y.Stiff D s) (p : Path.Homotopic.Quotient u v) (f : X ⟶ Y)
    (x : Y.HS (D ⋙ fiber (s u)) R i) :
    pullS _ R i f (hY.tr R i p x) = h.tr R i p (pullS _ R i f x) := by
  induction p with | mk p =>
    obtain ⟨y, rfl, -⟩ := hY.trPath_exists R i p x
    rw [tr_path, evS_def, evS_def, pullS_natS, pullS_natS]
    exact (h.tr_path ..).symm

lemma postS_tr {R' : Type} [Ring R'] (a : R →+ R')
    (p : Path.Homotopic.Quotient u v) (x : X.HS (D ⋙ fiber (s u)) R i) :
    X.postS _ i a (h.tr R i p x) = h.tr R' i p (X.postS _ i a x) := by
  induction p with | mk p =>
    obtain ⟨y, rfl, -⟩ := h.trPath_exists R i p x
    rw [tr_path, evS_def, evS_def, postS_natS, postS_natS]
    exact (h.tr_path ..).symm

lemma natS_tr {D' : C ⥤ SpaceOver B} (h' : X.Stiff D' s)
    (p : Path.Homotopic.Quotient u v) (f : D ⟶ D')
    (x : X.HS (D' ⋙ fiber (s u)) R i) :
    X.natS R i (whiskerRight f _) (h'.tr R i p x) =
      h.tr R i p (X.natS R i (whiskerRight f _) x) := by
  induction p with | mk p =>
    obtain ⟨y, rfl, -⟩ := h'.trPath_exists R i p x
    rw [tr_path, evS_def, evS_def, ← natS_comp_apply, ← natS_comp_apply]
    -- Both composites defining restriction are definitionally equal.
    have H := h.tr_path R i p (X.natS R i (whiskerRight f _) y)
    rw [evS_def, evS_def, ← natS_comp_apply, ← natS_comp_apply] at H
    exact H.symm

end Stiff

section


variable {C' : Type*} [Category* C'] (K : C ⥤ C') (D' : C' ⥤ SpaceOver B) (s : C(U, B))

lemma mapS_evS (R : Type) [Ring R] (i : ℤ)
    (e : C(T, B)) (t : T) {b : B} (ht : e t = b)
    (x : (X.map K).HS (D' ⋙ probe e) R i) :
    X.mapS K _ R i ((X.map K).evS D' R i e t ht x) =
      X.evS (K ⋙ D') R i e t ht (X.mapS K _ R i x) :=
  X.mapS_natS K R i _ x

private lemma bijective_square {A A' B B' : Type*} {u : A → A'} {v : B → B'}
    (hu : Function.Bijective u) (hv : Function.Bijective v) {f : A → B} {f' : A' → B'}
    (h : ∀ a, v (f a) = f' (u a)) : Function.Bijective f ↔ Function.Bijective f' := by
  rw [← hv.of_comp_iff', show v ∘ f = f' ∘ u from funext h, hu.of_comp_iff]

lemma stiff_map_iff : (X.map K).Stiff D' s ↔ X.Stiff (K ⋙ D') s := by
  constructor <;> intro h <;> constructor <;> intro R _ i T _ _ _ f t ht b e
  · exact (bijective_square (X.mapS ..).bijective (X.mapS ..).bijective
      (X.mapS_evS K D' R i (s.comp f) t e)).mp (h.bijective R i f t ht e)
  · exact (bijective_square (X.mapS ..).bijective (X.mapS ..).bijective
      (X.mapS_evS K D' R i (s.comp f) t e)).mpr (h.bijective R i f t ht e)

variable {X K D' s}

lemma Stiff.mapS_tr (h : (X.map K).Stiff D' s) (h' : X.Stiff (K ⋙ D') s)
    (R : Type) [Ring R] (i : ℤ)
    {u v : U} (p : Path.Homotopic.Quotient u v)
    (x : (X.map K).HS (D' ⋙ fiber (s u)) R i) :
    X.mapS K _ R i (h.tr R i p x) = h'.tr R i p (X.mapS K _ R i x) := by
  induction p with | mk p =>
    obtain ⟨y, rfl, -⟩ := h.trPath_exists R i p x
    rw [h.tr_path, mapS_evS, mapS_evS, h'.tr_path]

end

variable {X D} {s : C(U, B)}

lemma Stiff.of_iso (h : Y.Stiff D s) (e : X ≅ Y) : X.Stiff D s where
  bijective R _ i _ _ _ _ f t ht _ a :=
    (bijective_square (pullS_bijective_of_isIso _ _ _ e.hom)
      (pullS_bijective_of_isIso _ _ _ e.hom)
      (pullS_natS R i e.hom (whiskerLeft D (SpaceOver.ev (s.comp f) t a)))).mp (h.bijective R i f t ht a)

end OAI.NumberTheory.Transcendence.Cell
