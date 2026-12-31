module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Chart


/-!
# Washing out a discrepancy of widths

A notion of nominality and weaker scalar-nominality **on price classes**,
in all active geometry. For earlier probe entry.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Wall

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ ν : Type} [Finite σ]

/-- Nominal. -/
def Still (b : A.ChartBook σ) (θ : (σ → ℝ) →ₗ[ℝ] (ν → ℝ)) : Prop :=
  ∀ ⦃X⦄, b.shelf.Active X → ∀ x, θ x = 0 → b.price X x = 0

/-- Nominal modulo a vertical. -/
def Faint (b : A.ChartBook σ) (θ : (σ → ℝ) →ₗ[ℝ] (ν → ℝ)) : Prop :=
  ∀ ⦃X : A.Rig⦄, b.shelf.Active X → ∀ x, θ x = 0 → ∃ D, b.price X x = X.farm.cl D

theorem still_alcove (d : Dial S σ) : Still (A.alcove d) d.width := by
  intro X _ x e
  change X.farm.special.hrz (d.width x) = 0
  rw [e,map_zero]

variable {b : A.ChartBook σ} {θ : (σ → ℝ) →ₗ[ℝ] (ν → ℝ)}

theorem Still.faint (s : Still b θ) : Faint b θ :=
  fun _ a x e => ⟨0, (s a x e).trans (map_zero _).symm⟩

variable {ν' : Type} {ζ : (σ → ℝ) →ₗ[ℝ] (ν' → ℝ)}

theorem Still.weaken (s : Still b θ) (h : ∀ x, ζ x = 0 → θ x = 0) :
    Still b ζ :=
  fun _ a x e => s a x (h x e)

theorem Faint.weaken (s : Faint b θ) (h : ∀ x, ζ x = 0 → θ x = 0) :
    Faint b ζ :=
  fun _ a x e => s a x (h x e)

variable {X : A.Rig}

theorem Still.hor (s : Still b θ) (a : b.shelf.Active X) {x} (e : θ x = 0) :
    (b.q X).H ((b.q X).hor x) = 0 := by
  rw [Counter.H_hor]
  exact s a x e

theorem faint_lift (a : b.shelf.Active X) {x}
    (s : ∃ D, b.price X x = X.farm.cl D) :
    ∃ v, (b.q X).width v = x ∧ (b.q X).H v = 0 := by
  obtain ⟨D, eq⟩ := s
  change AG.VDivR (b.q X).M.param at D
  refine ⟨(b.q X).paint (x,D), rfl, ?_⟩
  rw [Counter.H_apply, Counter.fee_paint (b.q X) a.healthy.full]
  apply sub_eq_zero.mpr
  exact eq

theorem Faint.lift (s : Faint b θ) (a : b.shelf.Active X) {x} (e : θ x = 0) :
    ∃ v, (b.q X).width v = x ∧ (b.q X).H v = 0 :=
  faint_lift a (s a x e)

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
