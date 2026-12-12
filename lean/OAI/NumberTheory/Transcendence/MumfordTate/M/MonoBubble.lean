module

public import OAI.NumberTheory.Transcendence.Curves.Punctured
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! # Capturing loops by rational curves
This auxiliary interface will allow the measurement construction for
Paper 1 to prescribe monodromy while keeping the parameter space
an open subset of the line, with correct ground field and prescribed
behaviour at the cusp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Curves Path.Homotopic.Quotient

open scoped unitInterval

/-- Path class commutativity from a square, in a form with no casts. -/
lemma path_square {X : Type*} [TopologicalSpace X] {x y z w : X}
    (p : Path x y) (q : Path z w) (r : Path x z) (s : Path y w)
    (F : C(I × I, X))
    (hp : ∀ t, F (0, t) = p t) (hq : ∀ t, F (1, t) = q t)
    (hr : ∀ t, F (t, 0) = r t) (hs : ∀ t, F (t, 1) = s t) :
    (mk r).trans (mk q) = (mk p).trans (mk s) := by
  obtain ⟨p, rfl, rfl⟩ := p
  obtain ⟨q, rfl, rfl⟩ := q
  let H : p.Homotopy q := ⟨F, hp, hq⟩
  rw [show r = H.evalAt 0 from Path.ext (funext hr).symm,
    show s = H.evalAt 1 from Path.ext (funext hs).symm, ← mk_trans, ← mk_trans]
  let e : Path (0:I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  exact (eq.mpr (.map_trans_evalAt H e)).symm

section

variable {S T W α : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace W]
    {x : W} {g : C(S, W)} {γ : α → πpath x x}

/-- Capture loops (with a common choice of basepoint and path). -/
def Captures (g : C(S, W)) (γ : α → πpath x x) : Prop :=
  ∃ a, ∃ p : πpath x (g a), ∀ i, ∃ q : πpath a a, p.trans (q.map g) = (γ i).trans p

lemma Captures.of_comp {f : C(T, S)} (h : Captures (g.comp f) γ) : Captures g γ := by
  obtain ⟨t, p, hp⟩ := h
  refine ⟨f t, p, fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := hp i
  rw [map_comp] at hq
  exact ⟨q.map f, hq⟩

lemma Captures.of_factor (h : Captures g γ) (k : C(T, W)) (f : C(S, T))
    (he : ∀ s, k (f s) = g s) : Captures k γ :=
  .of_comp (f := f) ((ContinuousMap.ext he : k.comp f = g) ▸ h)

lemma Captures.comp (h : Captures g γ) (f : C(T, S))
    (h' : ∀ a, ∃ t, (Nonempty (πpath a (f t))) ∧ Function.Surjective
      (fun q : πpath t t ↦ q.map f)) :
    Captures (g.comp f) γ := by
  obtain ⟨a, p, hp⟩ := h
  obtain ⟨t, ⟨r⟩, hs⟩ := h' a
  refine ⟨t, p.trans (r.map g), fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := hp i
  obtain ⟨q', hq'⟩ := hs (r.symm.trans (q.trans r))
  refine ⟨q', ?_⟩
  rw [map_comp]
  change (p.trans (r.map g)).trans ((q'.map f).map g) = (γ i).trans (p.trans (r.map g))
  change q'.map f = _ at hq'
  rw [hq', trans_assoc]
  rw [πpath.map_trans, πpath.map_symm, πpath.map_trans, πpath.trans_symm_trans, ← trans_assoc, hq]
  exact trans_assoc ..

end

open Polynomial

/-- Polynomials exhibiting a rational curve through the cusp, in an
affine parameter space (with a distinguished last coordinate). -/
structure Bubble (ι : Type) where
  Q : ℚ[X]
  P : ι → ℚ[X]
  R : ℚ[X]

namespace Bubble

variable {ι : Type}

def val (b : Bubble ι) (z : ℂ) : (ι → ℂ) × ℂ :=
  ((fun i ↦ aeval z (b.P i) / aeval z b.Q), aeval z b.R / aeval z b.Q)

def safe (b : Bubble ι) (W : Set ((ι → ℂ) × ℂ)) : Set ℂ :=
  {z | aeval z b.Q ≠ 0 ∧ b.val z ∈ W}

lemma continuousAt_val (b : Bubble ι) (z : ℂ) (h : aeval z b.Q ≠ 0) :
    ContinuousAt b.val z :=
  (continuousAt_pi.mpr (fun i ↦ (b.P i).continuous_aeval.continuousAt.div
    b.Q.continuous_aeval.continuousAt h)).prodMk
    (b.R.continuous_aeval.continuousAt.div b.Q.continuous_aeval.continuousAt h)

lemma isOpen_safe (b : Bubble ι) {W : Set ((ι → ℂ) × ℂ)} (hW : IsOpen W) :
    IsOpen (b.safe W) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hq, hz⟩
  filter_upwards [b.Q.continuous_aeval.continuousAt.eventually_ne hq,
    b.continuousAt_val z hq (hW.mem_nhds hz)] with y hy hy'
  exact ⟨hy, hy'⟩

def map (b : Bubble ι) (W : Set ((ι → ℂ) × ℂ)) : C(b.safe W, W) where
  toFun z := ⟨b.val z, z.property.2⟩
  continuous_toFun := (continuous_iff_continuousAt.mpr fun z ↦
    (b.continuousAt_val _ z.property.1).comp continuous_subtype_val.continuousAt).subtype_mk _

end Bubble

/-- Auxiliary interface: finitely many prescribed loops can be captured
simultaneously by one rational curve, with control of its leading
coefficients at zero. -/
def BubbleTheorem : Prop :=
  ∀ {ι : Type} [Finite ι] {W : Set ((ι → ℂ) × ℂ)} (_ : IsOpen W)
    {x : W} {n : ℕ} (γ : Fin n → πpath x x) (u : ι → ℚ) (v : ℚ),
    ∃ b : Bubble ι, b.Q.eval 0 = 0 ∧ (∀ i, (b.P i).eval 0 = u i) ∧
      b.R.eval 0 = v ∧ Captures (b.map W) γ

end OAI.NumberTheory.Transcendence.MumfordTate.M
