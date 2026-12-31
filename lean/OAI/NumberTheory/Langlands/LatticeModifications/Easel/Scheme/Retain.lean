module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Valid

/-!
# Paying twice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

variable {N : Ac.{0}} [Tensor N] {r : RateCard} {c : Cost N} {w : Weave N Badge}
  {vol : (Col → ℝ) → ℝ} {j : Job}

open Insert

lemma Setup.valid (h : S.Setup d T r c w j) :
    (S.book d w).Valid T.kit.tokens :=
  h.legible.valid h.installation.valid

namespace Session

variable (h : S.Session d T r c w vol j)
include h

lemma upper (a : TestWord S.face T.kit j.R' A m) (q : S.Coat A) :
    c.rank ((S.book d w).v A) ≤ (vol A.widthR + g j) * (S.scale d r).unit m := by
  rw [← (div_le_iff₀ ((S.scale d r).unit_pos m)), ← h.toSetup.unit a]
  exact ((h.measure a.valid).rank a.toBox (test_nonempty a) q).1

lemma retained (a : TestWord S.face T.kit j.R' A m) (q : S.Coat A) :
    (vol A.widthR - 2 * g j) * (S.scale d r).unit m ≤ c.cost (w.retain (S.cell d A)) := by
  obtain ⟨X,x⟩ := a.toBox.split
  have t := a.principal x
  have e := ((h.measure t.valid).rank t.toBox (test_nonempty t) (q.mono x.subset)).2 x.plain
  rw [h.toSetup.unit t, ← h.toSetup.plain_retain t.valid x.plain,
    show X.widthR = A.widthR by unfold Tokens.widthR; rw [x.width]] at e
  have u := (S.scale d r).unit_pos m
  rw [le_div_iff₀ u] at e
  by_cases y : X = A
  · subst X
    exact (mul_le_mul_of_nonneg_right (by linarith only [g_pos j]) u.le).trans e
  have n : (A \ X).Nonempty := nonempty_iff_ne_empty.mpr fun z =>
    y (Subset.antisymm x.subset (sdiff_eq_empty_iff_subset.mp z))
  refine le_trans ?_ (h.pay t a (lift_cat x.subset) n (blank_principal x) (q.mono sdiff_subset)).1
  linarith only [e]

lemma rank (a : TestWord S.face T.kit j.R' A m) (q : S.Coat A) :
    |c.rank ((S.book d w).v A) / (S.scale d r).unit m - vol A.widthR| ≤ j.e := by
  have z : _ ≤ c.rank ((S.book d w).v A) :=
    (h.retained a q).trans (h.toSetup.meter.cost_src _)
  have y := h.upper a q
  have u := (S.scale d r).unit_pos m
  rw [← le_div_iff₀ u] at z
  rw [← div_le_iff₀ u] at y
  unfold g at y z
  rw [abs_le]
  constructor <;> linarith only [z,y,j.epos]

lemma push (a : TestWord S.face T.kit j.R' A m) (t : TestWord S.face T.kit j.R' C m)
    (k : CatWords A B C) (p : Blank B) (q : S.Coat C) :
    High c ((S.book d w).mul A B C) (j.e * (S.scale d r).unit m) := by
  have e := mul_nonneg j.epos.le ((S.scale d r).unit_pos m).le
  rcases B.eq_empty_or_nonempty with rfl | b
  · rw [← k.eq,union_empty]
    exact (High.empty h.toSetup.meter h.toSetup.valid a.valid).mono e
  refine (h.pay a t k b p (q.mono k.right)).2.mono ?_
  change _ + (c.rank ((S.book d w).v A) - _) ≤ _
  have x := h.retained a (q.mono k.left)
  have y := h.upper a (q.mono k.left)
  unfold g at *
  linarith only [x,y,e]

end Session
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
