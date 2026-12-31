module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

/-!
# Grid budgets from estimates instead of aspect ratio

For `pairing`:31. An additional way to qualify a grid (not
instead claiming new ways to get the estimates).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

open DG Probe _root_.CategoryTheory Emission Supply PIT

variable {A : DGCat.{0}} [Stable A] {C : TriCat.{0}}
    {d : ℕ}

local notation "Δ" => tests ℤ (one d) A

/-- Estimates with constant L. These do not depend on the budget. -/
structure Casual (p : Plate d 0) (F : C ⥤ (cat ℚ (one d) A).triCat)
    (P : Price A.triCat) (V : Price C) (Q : Price (cat ℤ (one d) A).triCat)
    (L : ℝ) : Prop where
  phase : V.Sends Q (π p F) (1/100)
  forward (X) : Q.mass ((π p F).obj X) ≤ L * V.mass X
  back (X) : V.mass X ≤ L * Q.mass ((π p F).obj X)
  finite : Exchanges d p.top Q P Δ (1/100)
  eval_mass {i} : grid p.top i → ∀ X, P.mass ((Δ i).obj X) ≤ L * Q.mass X
  eval_phase {i} : grid p.top i → Q.Sends P (Δ i) L
  box_mass (x) (hx : x = origin ∨ x = last d p.top)
    {X e} (he : 0 ≤ e) :
    (∀ i ∈ box (one d) x, P.mass ((Δ i).obj X) ≤ e) → Q.mass X ≤ L * e

structure Allows (d n : ℕ) (L : ℝ) (b : Budget) : Prop where
  projects {p : Plate d 0} {D A : DGCat.{0}} [Stable D] [Stable A]
    {E : Ac.{0}} [Abel E] [Measured E]
    {P : Price A.triCat} {H : AF A.triCat.ac E} (zeroth : P.Zeroth H)
    {F : D.triCat ⥤ (cat ℚ (one d) A).triCat} (e : TriCat.Exact F)
    {r : Raster p.panel D.triCat E} (agree : r.Agrees (p.draw e H))
    {V Q} (h : Casual p F P V Q L) (top : p.top = n) :
    (r.screen b).Projects V
  fits [Serre.Available.{0}] [Db.Law] [CanvasLaw]
    {I : Type} {U : UFrame I} {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {a : O.Scope}
    (v : Perspective g) (t : Beamlet O d) (r : Lens g) {p : Plate d 0}
    (h : t.SafeOn a p)
    {V : Price O.C} {Q} (est : Casual p (g.screen t.pencil) g.price.val V Q L)
    (top : p.top = n) :
    (t.band r h).Fits b V

structure CasualLaw : Prop where
  issue (d n : ℕ) (dn : d ≤ n) {L : ℝ} (l : 1 ≤ L)
    (N : ℕ) (large : 1000 * L * L ≤ N) : ∃ b : Budget, b.repeatBox = N ∧ Allows d n L b

  from_estimates {A : DGCat.{0}} [Stable A] {C : TriCat.{0}}
    {d : ℕ} {p : Plate d 0} {F : C ⥤ (cat ℚ (one d) A).triCat}
    {P V Q M} (h : Estimates p F P V Q M)
    {L : ℝ} (two : 2 ≤ L) (high : (d : ℝ) + 1 ≤ L) (cost : M ≤ L) :
    Casual p F P V Q L

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
