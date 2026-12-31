module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Mold
import Mathlib.Tactic.Linarith

/-!
# Additive discrepancy

Through equal depths along a string, boxes on the two sides differ
only up to an additive cost. Here we record a version following from
the in-cone contact laws; the cost needn't be sharp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
open ClockData
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace QuakeShape

/-- A slightly staggered native base depth. -/
def stagger (a : S.QuakeShape) (s : Bool) (p : Nat.Primes) (c : ℝ) :=
  (Accepts.exists_clear (a := a) (s := s) (.inl ⟨s, Or.inl rfl, rfl⟩) p ((p:ℝ)*c)).choose

lemma stagger_clear (a : S.QuakeShape) (s : Bool) (p : Nat.Primes) (c : ℝ) :
    a.Clear (fun _ => s) p ((p:ℝ)*c) (a.stagger s p c) :=
  (Accepts.exists_clear (s := s) (.inl ⟨s, Or.inl rfl, rfl⟩) _ _).choose_spec

def loss (a : S.QuakeShape) (p : Nat.Primes) (c : ℝ) :=
  max ‖a.stagger false p c‖ ‖a.stagger true p c‖

lemma loss_nonneg (a : S.QuakeShape) (p : Nat.Primes) (c : ℝ) :
    0 ≤ a.loss p c := (norm_nonneg _).trans (le_max_left ..)

lemma stagger_le (a : S.QuakeShape) (s : Bool) (p : Nat.Primes) (c : ℝ) (i) :
    a.stagger s p c i ≤ a.loss p c := by
  refine ((le_abs_self _).trans (norm_le_pi_norm (a.stagger s p c) i)).trans ?_
  cases s

  · exact le_max_left ..
  · exact le_max_right ..

end QuakeShape

namespace Scope.Quake
variable {q : l.Quake} {x y : q.Pair} {s : Bool} {r : S.Reading} {X : q.Loupe r}

abbrev ReadThrough (s : Bool) (x y : q.Pair) (d : ℝ) :=
  Tags.String.Box (Tags.depth p (Grain p)) (fun _ => d) (x.string s) (y.string s)

lemma ReadThrough.prev {d} (h : ReadThrough s x y d) (j : (q.profile s).Panel) :
    Coset.Close (Tags.depth p (Grain p) d) ((x.string s).prev j) ((y.string s).prev j) := by
  cases j
  · exact h.lat _
  · exact .refl ..

private lemma up (p : Nat.Primes) : (1:ℝ) ≤ p :=
  Nat.one_le_cast.mpr p.property.one_lt.le

lemma Ahead.read_shell (ha : q.Ahead) {t} (ht : 0 < t)
    (h : ∀ s, ReadThrough s X.center y t) :
    y ∈ X.shell (fun _ => t) := by
  constructor
  · exact ((ha.native false (X.center.loupe _) y (.const (up p) ht)).2 (h false)).1
  intro i
  refine ⟨0, rfl, Step.plates_zero.mpr ?_⟩
  rw [X.pre, X.post]
  exact ⟨(h _).prev _, (h _).post _⟩

variable {c t : ℝ} {z : S.clock.Osc → ℝ}

lemma Ahead.read_of_shell (ha : q.Ahead) (hc : q.Toll c) (ht : 0 < t)
    (hz : q.shape.Clear r p ((p:ℝ)*c) z)
    (hy : y ∈ X.shell (z + fun _ => t)) (s : Bool) :
    ReadThrough s X.center y t :=
  ha.coarse hc (hz.add_const (up p) ht.le) hy s ht fun i => by
    rw [add_comm t]
    exact add_le_add_left ((le_mul_of_one_le_left hc.1 (up p)).trans (hz.pos i).le) _

lemma Ahead.transfer (ha : q.Ahead) (hc : q.Toll c) (ht : 0 < t)
    (h : ReadThrough s x y (t + q.shape.loss p c)) (s' : Bool) :
    ReadThrough s' x y t := by
  let X := x.loupe (fun _ => s)
  apply ha.read_of_shell (X := X) hc ht (q.shape.stagger_clear s p c)
  refine X.antitone_shell ?_ ((ha.native s X y (.const (up p)
    (add_pos_of_pos_of_nonneg ht (q.shape.loss_nonneg p c)))).2 h)
  intro i
  change _ + t ≤ t + _
  rw [add_comm _ t]
  gcongr
  exact q.shape.stagger_le ..


lemma Ahead.mem_shell_base (ha : q.Ahead) (hc : q.Toll c) (ht : 0 < t)
    (h : ReadThrough s X.center y (t + (‖z‖ + q.shape.loss p c))) :
    y ∈ X.shell (z + fun _ => t) := by
  rw [← add_assoc] at h
  have hu : 0 < t + ‖z‖ := add_pos_of_pos_of_nonneg ht (norm_nonneg _)
  refine X.antitone_shell ?_ (ha.read_shell hu (ha.transfer hc hu h))
  intro i
  change z i + t ≤ t + ‖z‖
  rw [add_comm _ t]
  exact add_le_add_right ((le_abs_self _).trans (norm_le_pi_norm z i)) t

end Scope.Quake
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

