module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.MatchingOperators

/-!
# Nonarchimedean distance comparison

A CAT(0) realization gives one-sided bounds for admissible operators and an exact limit for operators satisfying the stronger cost condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit Pairing

variable {p : Plan} {f : SelectedScales p}

universe v

/-- A p-side metric realization, compared with a specified family `D` of distance
profiles on command-applied operands.

`pt` has to be defined everywhere, but its values off the allowed family don't
matter.
-/
structure Reflection (P : OperatorAdmissibility f) (X : Rack) (A : Type*) (good : A → Prop)
    (D : PairedOperator f X → A → PairedOperator f X → A → f.I → ℝ) where
  Y : Type v
  [metric : MetricSpace Y]
  [cat : CAT.Space Y]
  pt : PairedOperator f X → A → Y
  contract {g h} {x y} : P.arc.ok g → P.arc.ok h → good x → good y →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, dist (pt g x) (pt h y) ≤ D g x h y i + ε
  detect {g h} {x y} : P.same.ok g → P.same.ok h → good x → good y →
    Tendsto (D g x h y) f.V (𝓝 (dist (pt g x) (pt h y)))
  equivariant {g h g' h'} {x y} :
    P.arc.ok g → P.arc.ok h → P.arc.ok g' → P.arc.ok h' → good x → good y →
    (g⁻¹ * h).EventuallyEqLocal (g'⁻¹ * h') →
    dist (pt g x) (pt h y) = dist (pt g' x) (pt h' y)

attribute [instance] Reflection.metric Reflection.cat

variable {X : Rack}

namespace Reflection

variable {A : Type*} {P : OperatorAdmissibility f} {good : A → Prop} {D}
  (R : Reflection.{v} P X A good D)

lemma dist_le {g h} {x y} (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : good x) (hy : good y)
    {b} (lim : Tendsto (D g x h y) f.V (𝓝 b)) :
    dist (R.pt g x) (R.pt h y) ≤ b :=
  le_of_forall_pos_le_add fun ε pos =>
    ge_of_tendsto (lim.add_const ε) (R.contract hg hh hx hy ε pos)

lemma dist_mul {c g h} {x y} (hc : P.arc.ok c) (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : good x) (hy : good y) :
    dist (R.pt (c*g) x) (R.pt (c*h) y) = dist (R.pt g x) (R.pt h y) := by
  apply R.equivariant (P.arc.mul hc hg) (P.arc.mul hc hh) hg hh hx hy
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact .of_forall fun _ => .of_forall fun _ => rfl

lemma sameLoc {g h} {x} (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : good x) (e : g.EventuallyEqLocal h) :
    R.pt g x = R.pt h x := by
  rw [← dist_eq_zero, R.equivariant hg hh hh hh hx hx, dist_self]
  exact e.mono fun _ hi => hi.mono fun _ hb => by simp only [PairedOperator.loc_mul, PairedOperator.loc_inv, hb]

end Reflection

variable {w : Waist p} {E : StateFamily f}

def scene (s : p.P) (θ : f.I → Phases) (g : PairedOperator f X) (x : Family f E X)
    (h : PairedOperator f X) (y : Family f E X) (i : f.I) : ℝ :=
  dist (run (g.arch i) (x i s (θ i))) (run (h.arch i) (y i s (θ i)))

abbrev AdmissibleDistanceComparison (P : OperatorAdmissibility f) (H : ClosedPairs f w E) (s : p.P) (θ : f.I → Phases) (X : Rack) :=
  Reflection.{1} P X (Family f E X) (H.admissiblePair X) (scene s θ)

/-- Bounded displacement at cold for bounded commands. -/
def Controlled (E : StateFamily f) : Prop :=
  ∀ {X : Rack} {g : PairedOperator f X}, g.Bounded → ∃ C, ∀ᶠ i in f.V, ∀ s,
    dist (run (g.arch i) (StateLimit.cold (E i s) _)) (StateLimit.cold (E i s) _) ≤ C

structure DistanceComparison (P : OperatorAdmissibility f) (H : ClosedPairs f w E) (s : p.P) (θ : f.I → Phases) :
    Prop where
  controlled : Controlled E
  foil : ∀ (X : Rack), p.Sized X → Nonempty (AdmissibleDistanceComparison P H s θ X)

lemma Controlled.bdd (h : Controlled E)
    {H : ClosedPairs f w E} {x : Family f E X} (hx : H.admissiblePair X x)
    {g : PairedOperator f X} (hg : g.Bounded) :
    ∃ C, ∀ᶠ i in f.V, ∀ s t, dist (run (g.arch i) (x i s t)) (StateLimit.cold (E i s) _) ≤ C := by
  obtain ⟨a,hx⟩ := H.bounded hx
  obtain ⟨b,hg⟩ := h hg
  refine ⟨a+b, (hx.and hg).mono fun i hi s t => ?_⟩
  refine (dist_triangle ..).trans (add_le_add ?_ (hi.2 s))
  exact (dist_run ..).trans_le (hi.1 s t)

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
