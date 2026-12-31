module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Lace

/-!
# Rows and propagation through a grid

This formulation is independent of a category of objects behind the rows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

structure Rows (s : Format) (E : Ac.{0}) where
  value : s.Label → ℤ → E
  edge (t : s.Test) (k : ℕ) :
    Mor (value (s.atTerm t k) 0) (value (s.atTerm t (k+1)) 0)

namespace Rows

variable {s : Format} {E : Ac.{0}} [Abel E]

structure Laced (r : Rows s E) : Prop where
  lace (t) : Pair.Laced (s.last t) (fun k => r.value (s.atTerm t k)) (r.edge t)
  span {l i} (h : s.span l i) (k : ℤ) :
    (∀ j ∈ l, IsZeroA (r.value j k)) → IsZeroA (r.value i k)

namespace Laced

open CategoryTheory.Langlands

variable {r : Rows s E} (h : r.Laced)
include h

theorem exact (hz : ∀ i k, k ≠ 0 → IsZeroA (r.value i k)) :
    ∀ t, ExactChain (r.edge t) :=
  fun t => (h.lace t).exact (fun _ _ => hz _ _)

theorem high (ok : s.Ok) (b : ℤ)
    (box : ∀ k ≥ b, IsZeroA (r.value s.box k)) (i) :
    ∀ k ≥ b, IsZeroA (r.value i k) := by
  induction ok.reach i with
  | box => exact box
  | test t _ ih => exact (h.lace t).last b ih
  | span hl _ ih => exact fun k hk => h.span hl k (fun _ hj => ih _ hj k hk)


theorem concentrate (ok : s.Ok)
    (box : ∀ k ≠ 0, IsZeroA (r.value s.box k))
    (ex : ∀ t, ExactChain (r.edge t)) (i) :
    ∀ k ≠ 0, IsZeroA (r.value i k) := by
  induction ok.reach i with
  | box => exact box
  | test t _ ih => exact (h.lace t).last_concentrate (ex t) ih
  | span hl _ ih => exact fun k hk => h.span hl k (fun _ hj => ih _ hj k hk)

end Laced

end Rows

variable {C : TriCat.{0}}

/-- Shift tower centered on X. -/
noncomputable def tower (X : C) : Tower C where
  obj j := if j = 0 then X else C.shift X j
  step j := by
    have h (k) : (if k = 0 then X else C.shift X k) = C.shift X k := by split <;> simp [*]
    rw [h, h]
    exact C.susp_shift ..

namespace Screen

variable {s : Format} {E : Ac.{0}}

noncomputable def rows (R : Screen s C E) (X : C) : Rows s E where
  value i j := R.view i (C.pack ((tower X).obj j))
  edge t k := (R.edge t k).app _

lemma rows_value (R : Screen s C E) (X i j) :
    (R.rows X).value i j = obs (R.view i) X j := by
  by_cases h : j = 0 <;> simp [rows, tower, obs, h]

end Screen
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
