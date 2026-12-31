module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Motor.Score
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Production
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Lamps

/-!
Works estimate from split frames.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF _root_.Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open scoped TensorProduct Matrix.Norms.Elementwise
open Paint Reflect Costume Pricing Disc ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt Tube Index Axle Matrix LinearAlgebra.Langlands.MatrixTape LinearAlgebra.Langlands.MatrixTape

variable {p : ℕ}[Fact p.Prime]
variable {L : Type}[NontriviallyNormedField L]
variable {ι : Type}[Fintype ι]{d : ι → ℕ}

open Studio Store

variable [Theory][Theta][Divisors][TLaws][WittData]
variable [PeriodRings][PeriodRingModel][PeriodRealization]
variable [LExt.Theory p][Laws][Digit.PeriodAPI]
variable [LocalFld L][IsUltrametricDist L][NormedAlgebra ℚ_[p] L]

theorem works_split
    {f : Frame p d L} {z : Gp p → L} {k : ℕ} {sharp : Bool} {w : ∀ i, Fin (d i) → Fin (k + 1)}
    (flow : Flow p) (hf : f.Basic) (rc : ∀ i j k, Continuous (fun g => f.rho g i j k))
    (cz : Continuous z) (n : ∀ g, ‖z g‖ = 1)
    (F : ∀ i, SplitFrame k (w i) (fun g => z g • f.rho g i))
    (cancel : sharp = true → ∀ t, (∑ i, ∑ j, if (w i j).val = t then f.cold i * f.hot i else 0) = 0) :
    Works Venue.Physical f k sharp := by
  classical
  have : FiniteDimensional ℚ_[p] L := .of_locallyCompactSpace _
  obtain ⟨a, ha, pan⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr fun i => panel (F i))).exists
  obtain ⟨t, h⟩ := get_mask hf (fun i j => (w i j).val) sharp cancel
  obtain ⟨v, b, act, c, m⟩ := field_tape hf rc cz n t h.safe
  have wir := Costume.wired hf h v c fun g => ⟨_, n g, m g⟩
  obtain ⟨M⟩ := motor (f := f) (z := z) t (fun i => (F i).toDirectFrame) (fun i => (pan i).some)
    h v b act
  exact M.works ha flow (Nat.cast_pos.mpr (absDegree_pos L)) wir

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
