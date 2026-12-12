module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Atlas
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
import OAI.NumberTheory.Transcendence.Curves.Integrals.Affine

/-!
# Realization of the atlas

Glue in the tangent-endpoint results from Curves.Integrals.
Closes `AtlasExistence` from `Curves.FreeLine`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Curves.Series

section
variable {α : Type} [Finite α] [DecidableEq α] (p : α ↪ ℂ) (L : ℕ)

private def frame (x y : Port) : WFrame α L :=
  ⟨pathMatrix p y x L, fun _ => rfl⟩

variable [FreeLine]

private lemma rational (x y : Port) :
    (frame p L x y).rational = PathRat p y x L :=
  (pathMatrix_spec p y x L).span

private def web : Net p L where
  frame := frame p L
  mul x y z := by
    simp only [rational]
    exact fun _ ha _ hb => PathRat.mul_mem ha hb
  inertia x a h := by
    rw [rational]
    exact PathRat.inertia_mem p x L a h

private lemma web_rational (x y : Port) :
    ((web p L).frame x y).rational = PathRat p y x L :=
  rational ..

end

theorem AtlasExistence.assemblyStep [FreeLine] : AtlasExistence := by
  intro L
  exact ⟨{
    net := fun p => web p L
    ordinary := fun p x y hx hy =>
      (web_rational p L x y).trans (PathRat.ordinary hy hx L)
    push := by
      intro α β _ _ _ _ p q ι c e x y
      simp only [web_rational]
      exact fun v hv => ⟨relabel ι v,
        by simpa [scale, poleAffine] using
          PathRat.affine_mem (q := p) hv ι c 0 (by simpa),
        relabel_apply _ _⟩
    exp := by
      intro α _ p x y γ i
      rw [poleHolonomy, holonomy_apply _ _ (by simp)]
      exact exp_single_pole p i γ
  }⟩

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
