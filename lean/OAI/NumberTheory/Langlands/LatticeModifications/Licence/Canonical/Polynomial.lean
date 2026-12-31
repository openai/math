module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler

/-! # Euler polynomial of a licensed presentation -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open Lab

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {M : Metal} {S : Test ι}
    {G : DG.Graph} {R : Roll G S.Packet M.C.Obj} {m : Seal.Mode}
    {V : Venue (orthant ι)} {g : G.Rep V.C.Obj} {b : ℕ}

/-- The polynomial really computes evaluation charges, on every packet of rank 1. -/
theorem Canonical.euler (k : Canonical d S G M R m V.C V.P.price g)
    (h : V.P.Bench b) (w : Watch d M R V.P.price g) (X : V.C.Obj) :
    (∀ i, (V.P.χ X).degreeOf i ≤ d i) ∧
    ∀ a, S.rank a = 1 →
      M.price.Z ((w.seen a).obj X) = (V.P.χ X).eval (fun i => (S.label a i : ℂ)) := by
  obtain ⟨_, Q, c, _⟩ := k
  have t {l} (e : Lines S l) :
      (∀ i, (V.P.χ X).degreeOf i ≤ d i) ∧
      ∀ x, M.price.Z ((w.seen (l x)).obj X) = (V.P.χ X).eval (fun i => (x i : ℂ)) := by
    obtain ⟨p, deg, u, v⟩ := (c.model e).charge (w.view.h.obj X)
    have r : p = V.P.χ X := (orthant ι).ext_on_tube fun z hz =>
      ((v z hz).symm.trans ((w.display c hz).charge X)).trans (h.charge hz X)
    rw [← r]
    exact ⟨deg, u⟩
  obtain ⟨l, e⟩ := c.lines
  refine ⟨(t e).1, fun a ha => ?_⟩
  classical
  have e' : Lines S (Function.update l (S.label a) a) := by
    intro x
    by_cases hx : x = S.label a
    · rw [hx, Function.update_self]
      exact ⟨ha, rfl⟩
    · rw [Function.update_of_ne hx]
      exact e x
  simpa only [Function.update_self] using (t e').2 (S.label a)

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
