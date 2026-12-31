module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace

/-!
# The visibility hill of an airspace

Use box-speed rather than depth gauge as primary data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Iris

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

abbrev hill (a : Airspace s) : Hill l :=
  ⟨s.q, a.balanced, fun _ => (s.q.arr false).boxSpeed p s.w⟩

lemma near (a : Airspace s) (t : ℝ) (x y : a.scene.Strings) :
    a.scene.Near (t • a.hill.w) x y ↔ s.q.Contact s.w t (x ()) (y ()) := by
  have e : (t • a.hill.w) () = fun v => (s.q.arr false).boxSpeed p s.w v * t :=
    funext fun v => mul_comm t _
  constructor
  · intro h
    have h' := h ()
    rw [e] at h'
    exact h'
  · rintro h ⟨⟩
    rw [e]
    exact h

open FieldSetup.Scope.Quake

lemma hit (a : Airspace s) (c : Hill.Cell S) (t : ℝ) (z : s.Pair) :
    a.hill.Hit c t z ↔ ∃ g ∈ c, z.1.Link z.2 s.w t g := by
  constructor
  · rintro ⟨⟨g, hg, e⟩, h⟩
    exact ⟨g, hg, Pair.link_iff.mpr ⟨e, (a.near ..).mp h⟩⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨e, h⟩ := Pair.link_iff.mp h
    exact ⟨⟨g, hg, e⟩, (a.near ..).mpr h⟩

open Wall

variable (a : Airspace s)

lemma hill_dim : a.hill.shape.dim = S.clock.totalDim := by
  rw [Shape.dim, Fintype.sum_unique]
  exact (s.q.arr false).totalDim_eq

lemma hill_jacobian :
    a.hill.w.jacobian = ∏ j, s.w j ^ S.clock.dim j := by
  rw [Shape.Depths.jacobian, Fintype.prod_unique]
  let A := s.q.arr false
  change ∏ j, A.boxSpeed p s.w (A.profile.outIdx j) ^ A.profile.panelDim j =
    ∏ j, s.w j ^ A.clock.dim j
  refine Fintype.prod_equiv A.panelEquiv _ _ (fun j => ?_)
  rw [A.boxSpeed_out, A.panelDim_eq]

lemma hill_factor :
    1 / (a.hill.shape.dim.factorial : ℝ) / a.hill.w.jacobian = S.clock.kappa 0 s.w := by
  rw [hill_dim, hill_jacobian, ClockData.kappa, show S.clock.vol 0 = 1 by simp [ClockData.vol], mul_one]
  simp_rw [inv_pow, Finset.prod_inv_distrib]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
