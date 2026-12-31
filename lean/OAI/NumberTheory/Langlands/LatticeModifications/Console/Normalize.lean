module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Quote
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AI.AIRank

/-!
# Normalizing a trial by the marker price
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac
open Supply

variable {B : Bench} {W : Heart} {R : Graded B.N Grade} {e : B.Eye W}

namespace Screen

variable [GenerationAPI] (S : Screen R e) (w : e.Power)
include w
variable {v : Grade} (hv : S.allowed v)
include hv

theorem normalized (σ : B.N) (X : S.H.C) :
    len W.C (S.E (.atom v σ) X) = B.rank σ * len W.C (S.slot v X) := by
  obtain ⟨u⟩ := S.dressed w hv σ
  exact (u.len_eq _).symm.trans ((w.scales _).len_mul _)

theorem normalized_short (σ : B.N) {X Y} (f : Mor X Y) :
    shortfall ((S.E (.atom v σ)).map f) = B.rank σ * shortfall ((S.slot v).map f) := by
  obtain ⟨u⟩ := S.dressed w hv σ
  exact (shortfall_iso u f).symm.trans (shortfall_scale (w.scales _) _)

end Screen

/-- Fund a trial grade in units of its marker. -/
structure Budgeted (S : Screen R e) (v : Grade) (p Bnd : ℝ) : Prop where
  allowed : S.allowed v
  cost (X) : len W.C (S.slot v X) ≤ Bnd * len S.H.C X * p

theorem Budgeted.mk' [GenerationAPI] (h : Live e) (S : Screen R e)
    (v : Grade) (τ : B.N) {p C Bnd : ℝ} (pos : 0 < p)
    (fund : S.Funded (.atom v τ)) (rank : B.rank τ = 1/p)
    (bound : ∀ X, len W.C (S.E (.atom v τ) X) ≤ C * len S.H.C X)
    (big : C ≤ Bnd) : Budgeted S v p Bnd := by
  obtain ⟨w⟩ := h.power
  have hv : S.allowed v := fund ()
  refine ⟨hv, fun X => (div_le_iff₀ pos).mp ?_⟩
  calc
    _ = len W.C (S.E (.atom v τ) X) := by
      rw [S.normalized w hv τ, rank, one_div_mul_eq_div]
    _ ≤ _ := (bound X).trans (mul_le_mul_of_nonneg_right big ((len _).nonneg _))

namespace Trial

variable {S : Screen R e} (w : e.Power)
variable {n : ℕ} (T : Trial n) {m : Marker} {s : Scale}
variable {Bnd : ℝ}

theorem src_cost (b : 0 ≤ Bnd)
    (budget : ∀ j, Budgeted S (T.v j) (s.unit (T.bank.mark j)) Bnd)
    (σ P : B.N) (σrank : B.rank σ = 1 / s.unit m) (p : B.rank P = 1) (X : S.H.C) :
    len W.C (((stack fun i : Copies (T.bank.copies s m) =>
      (S.slot (T.v i.1)).seq (w.T.right P)).seq (w.T.right σ)) X) ≤ Bnd * len S.H.C X := by
  change len W.C ((w.T.right σ) (bipro fun i : T.bank.Copies s m =>
    w.T.right P (S.slot (T.v i.1) X))) ≤ _
  rw [(w.scales σ).len_mul, (len _).apply_bipro, σrank, one_div_mul_eq_div]
  refine (div_le_iff₀ (s.unit_pos _)).mpr (Bank.sum_le
    (mul_nonneg b ((len _).nonneg _)) fun i => ?_)
  rw [(w.scales _).len_mul, p, one_mul]
  exact (budget _).cost _

end Trial

end OAI.NumberTheory.Langlands.LatticeModifications.Console
