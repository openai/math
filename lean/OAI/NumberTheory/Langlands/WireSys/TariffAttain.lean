module

public import OAI.NumberTheory.Langlands.WireSys.Tariff
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-! Interaction with attainment: fee-zero cuts form an attainment-closed
subsystem; a replica-Cauchy family is automatically tight. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
open Filter

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y : C}

namespace Fees

variable (D : S.Fees)

/-- The subsystem of fee-zero cuts. -/
def clear : S.Sub where
  mem x := D.fee x = 0
  top := D.fee.top
  bot := D.fee.bot
  inf := D.fee.inf_eq_zero
  sup := D.fee.sup_eq_zero
  map f x h := le_antisymm ((D.map_le f _).trans h.le) (D.fee.nonneg _)
  pre f x h := le_antisymm ((D.pre_le f _).trans h.le) (D.fee.nonneg _)
  cyl Y _ _ h := by rw [D.cyl, h, zero_mul]

lemma mem_clear (x : S.pred X) : D.clear.mem x ↔ D.fee x = 0 := Iff.rfl

lemma cyl_le (x : S.pred X) (y : S.pred (X ⊗ₒ Y)) :
    D.fee x * S.mass Y ≤ D.fee y + dist (S.ten.cyl Y x) y := by
  rw [← D.cyl, dist_eq_rdist]; exact D.fee.lip ..

lemma attainClosed_clear : D.clear.AttainClosed := by
  intro X x hx
  rw [mem_clear]
  refine le_antisymm ?_ (D.fee.nonneg _)
  by_contra! h
  obtain ⟨Y, y, _, hy, hy'⟩ := hx _ h
  have hc := D.cyl_le x y
  rw [(D.mem_clear _).mp hy, zero_add] at hc
  exact hy'.not_ge hc

lemma replica_le {Z : C} (x : S.pred (X ⊗ₒ Y)) (y : S.pred (X ⊗ₒ Z)) :
    D.fee x * S.mass Z ≤ D.fee y * S.mass Y + S.replicaDist x y := by
  have h := D.fee.lip (S.ten.cyl12 Z x) (S.ten.cyl13 Y y)
  rw [replicaDist, dist_eq_rdist]
  refine le_trans ?_ (h.trans (add_le_add ?_ le_rfl))
  · rw [TensorPP.cyl12, D.map_iso, D.cyl]
  · exact (D.map_le ..).trans (by rw [TensorPP.cyl12, D.map_iso, D.cyl])

end Fees

namespace Tariff

variable (P : S.Tariff) {ι : Type*} {l : Filter ι}

lemma tight_replica {Y : ι → C} (x : ∀ i, S.pred (X ⊗ₒ Y i))
    (hY : ∀ i, S.mass (Y i) = 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in l, S.replicaDist (x i) (x j) ≤ ε) :
    P.Tight l x := by
  intro ε hε
  obtain ⟨j, hj⟩ := h (ε/2) (half_pos hε)
  obtain ⟨t, ht⟩ := ((P.decay (x j)).eventually_le_const (half_pos hε)).exists
  refine ⟨t, ?_⟩
  filter_upwards [hj] with i hi
  have hr := (P.fees t).replica_le (x i) (x j)
  rw [hY, hY, mul_one, mul_one] at hr
  simpa only [add_halves] using hr.trans (add_le_add ht hi)

/-- Transfer asymptotic clearness via approximations after spectator.
Used for horizontal cheapness. -/
lemma free_of_approx {x : ι → S.pred X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : C) (y : ι → S.pred (X ⊗ₒ Y)),
      0 < S.mass Y ∧ P.Free l y ∧
      ∀ᶠ i in l, dist (S.ten.cyl Y (x i)) (y i) < ε * S.mass Y) :
    P.Free l x := by
  refine tendsto_order.mpr ⟨fun _ ha ↦
    .of_forall fun i ↦ ha.trans_le ((P.fees 0).fee.nonneg _), fun ε hε ↦ ?_⟩
  obtain ⟨Y, y, hY, hy, ha⟩ := h (ε/2) (half_pos hε)
  filter_upwards [(hy.tendsto 0).eventually_le_const (mul_pos (half_pos hε) hY), ha]
    with i hi ha
  apply lt_of_mul_lt_mul_right _ hY.le
  have hi' := add_lt_add_of_le_of_lt hi ha
  rw [← add_mul, add_halves] at hi'
  exact ((P.fees 0).cyl_le ..).trans_lt hi'

end Tariff
end OAI.NumberTheory.Langlands.WireSys
