module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee

/-!
# Closing the wage office

If year-by-year matinees paying on a fixed book at fixed dimension
converge in mass and at the level of individual horizontal wages,
the limiting matinee with those stamps is valid too (provided it's trusted).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Matinee

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {I : Type} {u : Filter I}

/-- A matinee paying limit wages of matinees. -/
structure Retrospect (u : Filter I) (G : I → Matinee b) (F : Matinee b) : Prop where
  year (i) : (G i).Valid
  dim (i) : (G i).dim = F.dim
  mass {z} : z ∈ (orthant σ).ctube → Tendsto (fun i => (G i).mass z) u (𝓝 (F.mass z))
  trusted (l) : b.Trusted (F.wage l)
  wage {X} : b.shelf.Active X → ∀ {s}, (b.q X).dir.Eligible s → ∀ l,
    Tendsto (fun i => (G i).wage l X s) u (𝓝 (F.wage l X s))

namespace Retrospect
variable {G : I → Matinee b} {F : Matinee b} (h : Retrospect u G F)
    {X} {s : (b.q X).desk.Script}
include h

lemma bd : ∀ᶠ i in u, ((G i).showAt X s).totalDegree ≤ F.dim :=
  .of_forall fun i => (Film.degree _ _).trans_eq (h.dim i)

variable (x : b.shelf.Active X) (e : (b.q X).dir.Eligible s)
include x e

lemma rune (l) :
    Tendsto (fun i => runeAt 0 l ((G i).showAt X s)) u (𝓝 (F.wage l X s)) :=
  (h.wage x e l).congr fun i => ((h.year i).reflects x e l).symm

/-- Convergence of full wage polynomials. -/
lemma movie :
    Tendsto (fun i => (G i).showAt X s) u (𝓝 (F.showAt X s)) :=
  tendsto_spool h.bd (h.rune x e)

/-- Convergence under any fixed linear reading. -/
lemma payment (r : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) :
    Tendsto (fun i => r ((G i).showAt X s)) u (𝓝 (r (F.showAt X s))) :=
  tendsto_linear_degree (L := fun _ => r) h.bd (h.movie x e)
    (fun _ => tendsto_const_nhds)

omit x e

theorem valid [u.NeBot] : F.Valid where
  trusted := h.trusted
  reflects x' := fun e' => rune_spool h.bd (h.rune x' e')
  value x' := fun y c p =>
    le_of_tendsto_of_tendsto
      (h.payment x' (c.eligible y) _).norm ((h.mass p.ok).const_mul _)
      (.of_forall fun i => by
        have := (h.year i).value x' y c p
        rw [h.dim i] at this
        exact this)

end Retrospect

end OAI.NumberTheory.Langlands.LatticeModifications.Matinee
