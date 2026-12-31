module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Linear tariffs at a terminal photo

Uniform estimates at the component terminals yield continuity of the
booked charge in the input weight, without needing any bounds on
the bill map itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission Lab Filter

variable {F : Type} [Field F] [NumberField F]
  {g : FieldSetup F} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

structure Camera (a : E → q.Tariff D) (A B : Face) (t : Terrain l y) (w : ℝ)
    (d : ℕ) (k : ℝ) : Prop where
  bench : (q.terminal D A B t w).P.Bench d
  focus : (q.terminal D A B t w).Focused k (fun u => (a u).fee A B t w)

theorem camera_collect [Price.InitialAPI] [BookLaw] [V.CI]
    {a : E → q.Tariff D} {A B : Face} {T : J → Terrain l y} {W : J → ℝ}
    {d : ℕ} {k : ℝ} (h : ∀ᶠ j in V.f, Camera a A B (T j) (W j) d k)
    (s : Shift x b (q.finalYears W)) (i : R.Pad U) (Y : (D.hub x A i).C.Obj) :
    ∃ f : E →L[ℂ] ℂ, ∀ u, f u = (a u).collect A B T W s i Y := by
  have v : Venue.Crew V (fun j => q.terminal D A B (T j) (W j)) :=
    ⟨inferInstance, inferInstance, d, h.mono fun _ p => p.bench⟩
  exact (Venue.focus_pool v (x := fun j u => (a u).fee A B (T j) (W j))
    (k := k) (h.mono fun _ p => p.focus)).exists_test ((q.direct D A B T W s i).h.obj Y)

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
