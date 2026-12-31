module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Pal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment
import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# Horizontal pigment API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Rise

variable {l : S.Scope p} {I : Type} (g : Rise l I)

/-- Clock-faced horizontal widths. -/
abbrev Pigments (_g : Rise l I) := I → S.clock.Pigment → ℝ

def pane (_g : Rise l I) (d : Bool) :
    (S.clock.Pigment → ℝ) →ₗ[ℝ] (S.clock.Panel → ℝ) :=
  S.clock.span.comp (LinearMap.pi fun j => LinearMap.proj (d,j))

def split : g.Pigments →ₗ[ℝ] g.Palette where
  toFun u d j := g.pane d (u j.1) j.2
  map_add' u v := by
    ext
    simp
  map_smul' r u := by
    ext
    simp

theorem pane_apply (d x) : g.pane d x = S.clock.span (fun j => x (d,j)) := rfl

@[simp] theorem sectionAt_split (d i u) :
    g.sectionAt d i (g.split u) = g.pane d (u i) := rfl

theorem sumPair_split (u j) :
    g.sumPair (g.split u) j = S.clock.span (S.clock.bleed (u j.1)) j.2 := by
  change (g.pane false (u j.1) + g.pane true (u j.1)) j.2 = _
  rw [pane_apply, pane_apply, ← map_add]
  rfl

theorem pane_stain (d e w) :
    g.pane d (S.clock.stain e w) = if d = e then S.clock.span w else 0 := by
  rw [pane_apply]
  by_cases h : d = e
  · simp [ClockData.stain_apply, h]
  · have : (fun j => S.clock.stain e w (d,j)) = 0 := by
      ext
      simp [ClockData.stain_apply, h]
    rw [this, map_zero, ite_eq_right h]

@[simp] theorem pane_ink (d e t) :
    g.pane d (S.clock.ink e t) = if d = e then S.clock.span (S.clock.len t) else 0 :=
  pane_stain ..

theorem pane_bold (i) (x) (h : S.clock.Bold p (g.y i).order x) :
    (∀ d, g.pane d x = 0 ∨ g.Prism i d (g.pane d x)) ∧
    (∃ d, g.Prism i d (g.pane d x)) := by
  induction h with
  | @ink e t ht hs =>
    have hp : g.Prism i e (g.pane e (S.clock.ink e t)) := by
      rw [pane_ink, ite_eq_left rfl]
      exact ((g.y i).arr e).inBand_wallWidth p.2.pos ht hs
    refine ⟨?_, e, hp⟩
    intro d
    by_cases h : d = e
    · subst d; exact .inr hp
    · simp [h]
  | add _ _ hx hy =>
    simp only [map_add]
    constructor
    · intro d
      rcases hx.1 d with h | h
      · simpa [h] using hy.1 d
      · exact .inr (h.add' (hy.1 d))
    · obtain ⟨d,h⟩ := hx.2
      exact ⟨d, h.add' (hy.1 d)⟩
  | smul _ hr hx =>
    simp only [map_smul]
    constructor
    · intro d
      rcases hx.1 d with h | h
      · simp [h]
      · exact .inr (h.smul hr)
    · obtain ⟨d,h⟩ := hx.2
      exact ⟨d, h.smul hr⟩

theorem bright_split (u : g.Pigments) (h : ∀ i, S.clock.Bold p (g.y i).order (u i)) :
    g.Bright (g.split u) :=
  fun i => g.pane_bold i _ (h i)

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications
