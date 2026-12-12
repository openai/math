module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Frame
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

/-! # Simplex testing criterion for word periods -/

@[expose] public section
noncomputable section

open KaehlerDifferential AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open Analytic Cell Curve

namespace Curve

variable {k A α : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
  {x y : Sol (.id k) A} {n : ℕ}

def Tested (ω : Fin n → Ω[A⁄k]) (c : (raw x y n).HD 0) : Prop :=
  ∀ (s : k →+* ℂ) (p : Path (x.extend s) (y.extend s)),
    (∀ t, SmoothAt p.extend t) → PiecewiseSmooth p.extend →
      Raw.eval (affPath x y p) ((raw x y n).period s 0 c) =
        regularWord (.mk p) (List.ofFn ω)

abbrev Candidates (x y : Sol (.id k) A) (α : Type) (n : ℕ) :=
  ∀ w : Word α n, (raw x y w.val.length).HD 0

def pullClasses (d : Candidates x y α n) (w : Word α n) : (raw x y n).HD 0 :=
  pullD 0 (Raw.proj _ _ w.isLe) (d w)

lemma integrates_pullClasses [Geo.Comparison] [IteratedComparison]
    {ω : α → Ω[A⁄k]} {d : Candidates x y α n}
    (h : ∀ w, Tested (ω ∘ w.val.get) (d w)) : Integrates ω (pullClasses d) := by
  intro s γ
  obtain ⟨p, rfl, hp, hc⟩ := IteratedComparison.smooth γ
  refine ⟨p, rfl, fun w => ?_⟩
  erw [pullClasses, period_pullD, Raw.eval_proj, h w s p hp hc]
  rw [← List.map_ofFn, List.ofFn_get]

end Curve

def SimplexClasses : Prop :=
  ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (x y : Sol (.id k) A) {n : ℕ} (ω : Fin n → Ω[A⁄k]),
    ∃ c : (raw x y n).HD 0, Tested ω c

def LogSimplexClasses : Prop :=
  ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (x y : Sol (.id k) A) {n : ℕ} (ω : Fin n → Ω[A⁄k]),
    (∀ i, ∃ u : Aˣ, ω i = (u⁻¹).val • D k A u.val) →
    ∃ c ∈ (raw x y n).FD 0 n, Tested ω c

theorem WordPeriods.assemblyStep [Geo.Comparison] [IteratedComparison]
    (h : SimplexClasses) : WordPeriods where
  exists_integrates {k A α} _ _ _ _ x y n ω := by
    choose d hd using fun (w : Word α n) => h x y (ω ∘ w.val.get)
    exact ⟨_, integrates_pullClasses hd⟩

end OAI.NumberTheory.Transcendence.Curves.Cobar
