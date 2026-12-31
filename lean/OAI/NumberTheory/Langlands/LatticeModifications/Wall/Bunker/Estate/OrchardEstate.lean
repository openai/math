module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.SitePolicy

/-!
# Estates

A space of horizontal classes on a bunker, and a cone of widths:
those to be served by KS pairings. They should each have access to
interior curvature on some stage. No rationality requirements.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}

structure Estate (B : Bunker S) (σ : Type) where
  wide : (σ → ℝ) → Prop
  credit : Prop
  L (i) : (σ → ℝ) →ₗ[ℝ] B.Line i

namespace Estate

variable {σ : Type} (E : B.Estate σ)

def H (i) (x : σ → ℝ) (d : B.Fee i) : B.Line i := E.L i x - (B.M i).cl d

def weak (x : σ → ℝ) (a : B.Site → ℝ) : Prop :=
  ∃ i d, B.fee i d = a ∧ E.H i x d ∈ (B.M i).special.gd.weak

def hot (x : σ → ℝ) (a : B.Site → ℝ) : Prop :=
  ∃ i d, B.fee i d = a ∧ E.H i x d ∈ (B.M i).special.gd.positive

def Access (i : B.I) (x : σ → ℝ) : Prop :=
  ∃ d, E.H i x d ∈ (B.M i).special.gd.positive

structure Sound : Prop extends B.Policy where
  pull {i j f} : f ∈ B.moves i j → ∀ x, EPicR.pull f.map (E.L i x) = E.L j x
  wide_add {x y} : E.wide x → E.wide y → E.wide (x+y)
  wide_smul {x} {t : ℝ} : E.wide x → 0 < t → E.wide (t • x)
  access {x} : E.wide x → ∃ i, E.Access i x

lemma H_zero (i) (x) : E.H i x 0 = E.L i x := by simp [H]

lemma H_add (i) (x y d e) : E.H i (x+y) (d+e) = E.H i x d + E.H i y e := by
  unfold H
  rw [map_add, map_add]
  abel

lemma H_sub (i) (x y d e) : E.H i (x-y) (d-e) = E.H i x d - E.H i y e := by
  unfold H
  rw [map_sub, map_sub]
  abel

lemma H_smul (i) (t : ℝ) (x d) : E.H i (t • x) (t • d) = t • E.H i x d := by
  rw [H, map_smul, map_smul, ← smul_sub]; rfl

lemma H_shift (i) (x d) (r : ℝ) :
    E.H i x (d + r • VDivR.scalar _) = E.H i x d := by simp [H]

variable {E} {i j : B.I} {f : (B.M i).Transplant (B.M j)}
variable {x : σ → ℝ} {a : B.Site → ℝ}

lemma weak_at {d} (h : E.H i x d ∈ (B.M i).special.gd.weak) :
    E.weak x (B.fee i d) := ⟨i, d, rfl, h⟩

lemma hot_at {d} (h : E.H i x d ∈ (B.M i).special.gd.positive) :
    E.hot x (B.fee i d) := ⟨i, d, rfl, h⟩

lemma weak_hor (h : E.L i x ∈ (B.M i).special.gd.weak) : E.weak x 0 :=
  ⟨i, 0, map_zero _, by rwa [H_zero]⟩

lemma weak_mem (h : E.weak x a) : a ∈ B.costs := by
  obtain ⟨_, _, rfl, _⟩ := h
  exact B.fee_mem _ _

lemma hot_weak (h : E.hot x a) : E.weak x a := by
  obtain ⟨i,d,rfl,h⟩ := h
  exact weak_at (GD.positive_weak h)

namespace Sound

variable (p : E.Sound)
include p

lemma pull_H (hf : f ∈ B.moves i j) (x d) :
    EPicR.pull f.map (E.H i x d) = E.H j x (f.fee d) := by
  rw [H, H, map_sub, p.pull hf, (p.transfer hf).cl]

lemma pull_rep (hf : f ∈ B.moves i j) (ha : B.Has i a) (x) :
    EPicR.pull f.map (E.H i x (B.rep i a)) = E.H j x (B.rep j a) := by
  rw [p.pull_H hf, p.rep_move ha hf]

lemma eventually_weak (h : E.weak x a) :
    ∀ᶠ i in B.skyfilter,
      B.Has i a ∧ E.H i x (B.rep i a) ∈ (B.M i).special.gd.weak := by
  obtain ⟨i,d,rfl,h⟩ := h
  filter_upwards [B.eventually_below i] with j b
  refine ⟨(B.has_fee i d).above b, ?_⟩
  obtain ⟨f,hf⟩ := b
  rw [p.rep_eq (fee_move hf d), ← p.pull_H hf]
  exact GD.weak_pull f.map h

lemma access_above (b : B.Below i j) (h : E.Access i x) : E.Access j x := by
  obtain ⟨f,hf⟩ := b
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, _, ve⟩ := (p.transfer hf).relative
  obtain ⟨u, _, hu⟩ := ve hd
  rw [p.pull_H hf] at hu
  refine ⟨f.fee d + u • e, ?_⟩
  rwa [H, map_add, map_smul, ← sub_sub]

lemma eventually_access (hx : E.wide x) :
    ∀ᶠ i in B.skyfilter, E.Access i x :=
  let ⟨i,h⟩ := p.access hx
  (B.eventually_below i).mono fun _ b => p.access_above b h

end Sound
end Estate

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
