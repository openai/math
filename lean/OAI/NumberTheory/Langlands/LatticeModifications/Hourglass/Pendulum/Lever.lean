module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Grid
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Matrix
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matrix comparison by low-loss spectator insertions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

structure Lever (B : Bench) (κ ι : Type) (D E : B.N) where
  aux : ι → B.N
  X : κ → ι → B.N
  Y : ι → B.N
  push : ∀ k i, Mor (X k i ⊗ₒ D) (Y i ⊗ₒ E)

namespace Lever

variable {B : Bench} {κ ι : Type} {D E : B.N}
  (P : Lever B κ ι D E)

abbrev src (k : κ) (i : ι) := P.aux i ⊗ₒ P.X k i

abbrev tgt (i : ι) := P.aux i ⊗ₒ P.Y i

variable {H : Heart} (e : B.Eye H) [Fintype κ]

/-- Input row (before auxiliary). -/
abbrev row (i : ι) := bipro.desc fun k => P.push k i

def Fine (δ : ℝ) :=
  ∀ i, B.rank (bipro fun k => P.X k i ⊗ₒ D) - e.cost (B.F.map (P.row i)) ≤ δ

variable [Fintype ι]

def grid : Grid B κ ι where
  X k := bipro (P.src k) ⊗ₒ D
  Y := bipro P.tgt ⊗ₒ E
  A k i := P.src k i ⊗ₒ D
  C i := P.tgt i ⊗ₒ E
  x k := (Slots.std (P.src k)).wr D
  y := (Slots.std P.tgt).wr E
  path k i := B.F.map (append (P.aux i) (P.push k i))

theorem handles {δ : ℝ} (h : P.Fine e δ) :
    P.grid.Handles e (fun i => B.rank (P.aux i) * δ) := by
  intro i
  let Z (k) := P.X k i ⊗ₒ D
  let test := B.A.wl (P.aux i) (B.F.map (P.row i)) ≫ₐ
    B.F.map (tAssoc (P.aux i) (P.Y i) E).inv
  refine ⟨{
    U := P.aux i ⊗ₒ bipro Z
    V := fun k => P.aux i ⊗ₒ Z k
    cut := (Slots.std Z).wl (P.aux i)
    leg := fun k => B.F.map (tAssoc (P.aux i) (P.X k i) D).inv
    test := test
    part := fun k => ?_
    rank := fun k => ?_
  }, ?_⟩
  · change B.A.wl _ (B.F.map (bipro.incl Z k)) ≫ₐ test =
      B.F.map (tAssoc (P.aux i) (P.X k i) D).inv ≫ₐ B.F.map (append _ (P.push k i))
    unfold test
    rw [← raₐ% B.A.wl_seq, ← AF.map_seq]
    have t : bipro.incl Z k ≫ₐ P.row i = P.push k i := bipro.incl_desc ..
    rw [t, Active.wl_passive, ← AF.map_seq, ← AF.map_seq, append, raₐ% (tAssoc _ _ _).inv_hom]
  · change B.rank (_ ⊗ₒ (P.X k i ⊗ₒ D)) = B.rank ((P.aux i ⊗ₒ P.X k i) ⊗ₒ D)
    simp only [B.rank_tensor, mul_assoc]
  · change B.rank (P.aux i ⊗ₒ bipro Z) - e.cost test ≤ _
    have hi := B.F.map_isIso (tAssoc (P.aux i) (P.Y i) E).inv_isIso
    unfold test
    rw [e.cost_seq_iso _ hi, e.cost_wl, B.rank_tensor,
      mul_comm (e.cost _), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h i) (B.rank_nonneg _)

theorem compare {ι' : Type} [Fintype ι'] (Q : Lever B κ ι' D E)
    (hd : B.rank D = 1) (he : B.rank E = 1)
    {δ : ℝ} (ph : P.Fine e δ) (qh : Q.Fine e δ)
    (f : ∀ k i j, B.Arr (P.src k i) (Q.src k j))
    (g : ∀ i j, B.Arr (P.tgt i) (Q.tgt j))
    (sq : ∀ k i j,
      B.A.wr (f k i j) D ≫ₐ B.F.map (append (Q.aux j) (Q.push k j)) =
      B.F.map (append (P.aux i) (P.push k i)) ≫ₐ B.A.wr (g i j) E) :
    Tracks (∑ k, e.cost (matrix (P.src k) (Q.src k) (f k)))
      (e.cost (matrix P.tgt Q.tgt g))
      (∑ k, B.rank (bipro (P.src k))) (B.rank (bipro P.tgt))
      ((∑ i, B.rank (P.aux i)) * δ)
      ((∑ j, B.rank (Q.aux j)) * δ) := by
  have t := P.grid.compare e Q.grid
    (fun k => B.A.wr (matrix (P.src k) (Q.src k) (f k)) D)
    (B.A.wr (matrix P.tgt Q.tgt g) E) (P.handles e ph) (Q.handles e qh)
  simp only [grid, Slots.entry_wr, entry_matrix, e.cost_wr, B.rank_tensor,
    hd, he, mul_one, ← Finset.sum_mul] at t
  exact t sq

end Lever
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
