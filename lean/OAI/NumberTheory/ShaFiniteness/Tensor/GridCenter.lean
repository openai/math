module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Grids
public import OAI.NumberTheory.ShaFiniteness.Tensor.Tree
public import OAI.NumberTheory.HeckeWeil.AR.Polar

/-!
# CAT(0) center under ultralimit of grid averages

We use the quadratic minimization theorem again with an invariant mean
instead of finite expectations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
namespace Tensor.Grids
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

lemma upper {f : ℚ → ℝ} {c : ℝ} (h : ∀ q, f q ≤ c) (n : ℕ) :
    avg n f ≤ c := (mono n h).trans (const n c).le

lemma lower {f : ℚ → ℝ} {c : ℝ} (h : ∀ q, c ≤ f q) (n : ℕ) :
    c ≤ avg n f := (const n c).ge.trans (mono n h)

/-- A bounded family indexed by log-scale. -/
structure Family (X : Type*) [Cat X] where
  f : ℚ → X
  bdd : ∃ B, ∀ q, size (f q) ≤ B

namespace Family
variable {X : Type*} [Cat X]
variable (a : Family X) (u : Ultrafilter ℕ)

lemma bdd_dist (x : X) : ∃ B, ∀ q, dist (a.f q) x ≤ B := by
  obtain ⟨B,hB⟩ := a.bdd
  exact ⟨B + dist 0 x, fun q => (dist_triangle _ 0 x).trans (add_le_add (hB q) le_rfl)⟩

def cost (x : X) (q : ℚ) : ℝ := dist (a.f q) x ^ 2

def energy (x : X) : ℝ := limUnder (u : Filter ℕ) (fun n => avg n (a.cost x))

lemma avg_cost_nn (x : X) (n) : 0 ≤ avg n (a.cost x) := lower (fun _ => sq_nonneg _) _

lemma tendsto (x : X) :
    Tendsto (fun n => avg n (a.cost x)) ↑u (𝓝 (a.energy u x)) := by
  obtain ⟨B,hB⟩ := a.bdd_dist x
  have mem (n) : avg n (a.cost x) ∈ Set.Icc 0 (B^2) :=
    ⟨a.avg_cost_nn _ _, upper (fun q => pow_le_pow_left₀ dist_nonneg (hB q) _) _⟩
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (u.map (fun n => avg n (a.cost x))) (show Set.Icc 0 (B^2) ∈ _ from
      Eventually.of_forall (f := (u : Filter ℕ)) mem)
  exact tendsto_nhds_limUnder ⟨z,hz⟩

lemma energy_nn (x : X) : 0 ≤ a.energy u x :=
  ge_of_tendsto' (a.tendsto u x) (a.avg_cost_nn x)

lemma quad : Quad Set.univ (a.energy u) := by
  intro x _ y _ t
  refine le_of_tendsto_of_tendsto' (a.tendsto _ _)
    ((((a.tendsto u x).const_mul _).add ((a.tendsto u y).const_mul _)).sub_const _) (fun n => ?_)
  have h : a.cost (chord x y t) ≤ (1 - (t:ℝ)) • a.cost x + (t:ℝ) • a.cost y -
    (fun _ => (1 - (t:ℝ)) * t * dist x y ^ 2) := fun q => cn x y t _
  simpa [const] using mono n h

lemma closed (r : ℝ) : IsClosed {x | a.energy u x ≤ r} := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨B,hB⟩ := a.bdd_dist z
  have inc : closure {x | a.energy u x ≤ r} ⊆
      {x | a.energy u z ≤ r + 2 * dist x z * B} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro x (hx : a.energy u x ≤ r)
    refine le_trans ?_ (add_le_add hx le_rfl)
    refine le_of_tendsto_of_tendsto' (a.tendsto u z) ((a.tendsto u x).add_const _) (fun n => ?_)
    rw [← sub_le_iff_le_add', ← map_sub]
    refine upper (fun q => ?_) _
    change dist (a.f q) z ^ 2 - dist (a.f q) x ^ 2 ≤ _
    nlinarith [hB q, dist_nonneg (x := x) (y := z), dist_triangle (a.f q) x z,
      dist_nonneg (x := a.f q) (y := z), sq_nonneg (dist (a.f q) x - dist (a.f q) z)]
  simpa using inc hz

lemma hasMin : ∃ x ∈ Set.univ, IsMinOn (a.energy u) Set.univ x := by
  refine (a.quad u).exists_min .univ isClosed_univ.isComplete ⟨0,trivial⟩ ?_
    (fun r => isClosed_univ.inter (a.closed u r))
  use 0
  rintro _ ⟨x,_,rfl⟩
  exact a.energy_nn u x

def center : X := (a.hasMin u).choose

lemma minimal (x : X) : a.energy u (a.center u) ≤ a.energy u x :=
  (a.hasMin u).choose_spec.2 (Set.mem_univ x)

lemma unique {x : X} (h : a.energy u x ≤ a.energy u (a.center u)) :
    x = a.center u :=
  (a.quad u).unique .univ trivial (fun _ _ => a.minimal u _) trivial h

lemma reindex {a b : Family X} {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (p : ℚ) (e : ∀ q, a.f (q + p) = b.f q) :
    a.center u = b.center u := by
  have key (x : X) : b.energy u x = a.energy u x := by
    rw [← sub_eq_zero]
    obtain ⟨B,hB⟩ := a.bdd_dist x
    have h (q) : |a.cost x q| ≤ B ^ 2 := by
      rw [cost, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (hB q) _
    have ht := (tendsto_translate p h).mono_left hu
    have e' : (fun q => a.cost x (q+p)) = b.cost x := by funext q; simp only [cost, e]
    rw [e'] at ht
    exact tendsto_nhds_unique ((b.tendsto u x).sub (a.tendsto u x)) ht
  apply b.unique
  rw [key, key]
  exact a.minimal u _

end Family
end Tensor.Grids
end OAI.NumberTheory.ShaFiniteness
