module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Hush
public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Revival.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Wash


/-!
# Bare quietness at any revived scene

Transfer desk-trivial quietness, not just vanishing horizontal classes:
use verticals (absorbed into the quiet lift) in the merger.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open _root_.CategoryTheory DG Lab Wall Recovery

variable {σ : Type} [Finite σ] {I : Type} [BookLaw]
    {R : Roster} {S : Shape R}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} {dim : ℕ}

section

variable {Q : Counter S σ} {b : Bundle U Q}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {l : (A.sec m).C ⟶ b.merger.C}
    (r : b.Revival f l) (h : Q.Healthy)
    (a : (A.sec m).Staffed) (v : Till.League U b.T dim)

include r h a v

/-- Width of any desk-trivial lift is silent at recovery. -/
theorem silent_bare {z} (s : Q.desk.trivialOn Q.desk.top z) :
    (A.sec m).P.Silent (Q.width z) :=
  r.quiet h a v.crew.mix (w := rc z) (fun X _ => silent_merger v s X)

end

variable {D : Ordnance S} {B : D.ChartBook σ} {X : D.Rig}
    {b : Bundle U (B.q X)}
    {f : (A.sec m).C ⟶ b.mixFlat.C} {l : (A.sec m).C ⟶ b.merger.C}
    {ν : Type} {θ : (σ → ℝ) →ₗ[ℝ] (ν → ℝ)}

theorem faint_silent (r : b.Revival f l) (x : B.shelf.Active X)
    (a : (A.sec m).Staffed) (v : Till.League U b.T dim)
    {u} (s : ∃ D, B.price X u = X.farm.cl D) :
    (A.sec m).P.Silent u := by
  obtain ⟨z,rfl,c⟩ := faint_lift x s
  apply silent_bare r x.healthy a v
  rw [Counter.desk_trivial,c]
  intro _ _ _ _ _ _
  exact map_zero _

/-- Finale nominality even on joints. -/
theorem faint_nominal (r : b.Revival f l) (x : B.shelf.Active X)
    (a : (A.sec m).Staffed) (v : Till.League U b.T dim) (s : Faint B θ) :
    (A.sec m).P.Nominal θ :=
  fun _ e => faint_silent r x a v (s x _ e)

/-- Annual nominality. -/
theorem still_nominal {P : A.Passbook (B.q X).dir} (p : P.Valid m dim)
    (a : (A.sec m).Staffed) (x : B.shelf.Active X) (s : Still B θ) :
    (A.sec m).P.Nominal θ :=
  p.nominal a (fun _ e => s x _ e)

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
