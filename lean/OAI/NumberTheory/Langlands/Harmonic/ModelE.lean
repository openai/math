module

public import OAI.NumberTheory.Langlands.Harmonic.Model
public import OAI.NumberTheory.Langlands.CGrade.Fixed

/-!
# Twists of the model and invariant spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (E)

/-- Model with finite-dimensional coefficients E. -/
abbrev RE (n : ℕ) := E ⊗π[ℂ] H.R n

/-- Its grading. -/
abbrev grE (n : ℕ) : CGrade (H.RE E n) := (H.R n).gr.twist E

variable {E}

/-- Simultaneous coefficient and leg substitution. -/
abbrev pullRE (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (u : E →L[ℂ] F) : H.RE E n →L[ℂ] H.RE F m :=
  map u (H.pullR s).L

lemma pullRE_pres (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (u : E →L[ℂ] F) : (H.grE E n).Pres (H.grE F m) (H.pullRE s u) :=
  CGrade.Pres.twist (fun _ _ hx => (H.pullR s).homog hx) u

lemma pullRE_comp {k}
    (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (t : free (TimeGroup K) k ⟶ free (TimeGroup K) m)
    (u : E →L[ℂ] F) (v : F →L[ℂ] G) :
    H.pullRE (t ≫ s) (v.comp u) = (H.pullRE t v).comp (H.pullRE s u) := by
  rw [pullRE,pullR_comp]
  exact map_comp v _ u _

lemma pullRE_id (n) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    H.pullRE (𝟙 (free _ n)) (.id _ E) = .id _ _ := by
  rw [pullRE,pullR_id]
  exact map_id ..

/-- Twisted product with coefficient multiplication. -/
abbrev prodRE (n) (f : E →L[ℂ] F →L[ℂ] G) :
    H.RE E n →L[ℂ] H.RE F n →L[ℂ] H.RE G n :=
  (H.R n).prodTwist f

lemma prodRE_homog (f : E →L[ℂ] F →L[ℂ] G)
    {i j x y} (hx : (H.grE E n).Homog i x) (hy : (H.grE F n).Homog j y) :
    (H.grE G n).Homog (i+j) (H.prodRE n f x y) :=
  (H.R n).prodTwist_homog f hx hy

variable {Γ : Type}
    (s : Γ → (free (TimeGroup K) n ⟶ free (TimeGroup K) n))
    (ρ : Γ → E →L[ℂ] E) (τ : Γ → F →L[ℂ] F) (σ : Γ → G →L[ℂ] G)

/-- Invariant space. For stacks `s` will be a left action and `ρ` a right action,
but here we don't require these. -/
abbrev invar : Submodule ℂ (H.RE E n) :=
  CGrade.fixed (fun a => H.pullRE (s a) (ρ a))

lemma mem_invar (x) :
    x ∈ H.invar s ρ ↔ ∀ a, H.pullRE (s a) (ρ a) x = x := .rfl

/-- Invariant space in a given degree. -/
abbrev invarPiece (i : ℤ) : Submodule ℂ (H.RE E n) :=
  (H.grE E n).fixedPiece (fun a => H.pullRE (s a) (ρ a)) i

lemma mem_invarPiece (i x) :
    x ∈ H.invarPiece s ρ i ↔
      (H.grE E n).Homog i x ∧ x ∈ H.invar s ρ := .rfl

lemma prodRE_invar (f : E →L[ℂ] F →L[ℂ] G)
    (hf : ∀ a v w, σ a (f v w) = f (ρ a v) (τ a w))
    {x y} (hx : x ∈ H.invar s ρ) (hy : y ∈ H.invar s τ) :
    H.prodRE n f x y ∈ H.invar s σ := by
  intro a
  calc
    _ = H.prodRE n f (H.pullRE (s a) (ρ a) x) (H.pullRE (s a) (τ a) y) :=
      (H.R n).prodTwist_natural f f (H.pullR (s a)) (ρ a) (τ a) (σ a) (hf a) x y
    _ = _ := by rw [hx a,hy a]

lemma pullRE_invar {Δ : Type}
    (t : Δ → (free (TimeGroup K) m ⟶ free (TimeGroup K) m))
    (τ : Δ → F →L[ℂ] F)
    (j : free (TimeGroup K) m ⟶ free (TimeGroup K) n)
    (u : E →L[ℂ] F)
    (h : ∀ a, ∃ b, t a ≫ j = j ≫ s b ∧ (τ a).comp u = u.comp (ρ b))
    {x} (hx : x ∈ H.invar s ρ) :
    H.pullRE j u x ∈ H.invar t τ := by
  intro a
  obtain ⟨b,hb,hc⟩ := h a
  calc
    _ = H.pullRE (t a ≫ j) ((τ a).comp u) x := by rw [pullRE_comp]; rfl
    _ = _ := by rw [hb,hc,pullRE_comp,ContinuousLinearMap.comp_apply,hx b]

end OAI.NumberTheory.Langlands.Harmonic
