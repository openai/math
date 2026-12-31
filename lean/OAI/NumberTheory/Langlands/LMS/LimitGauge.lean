module

public import OAI.NumberTheory.Langlands.LMS.Data
public import OAI.NumberTheory.Langlands.VLimitDyadic
import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Bounds through ultralimits
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.Langlands.LMS

variable {I : Type} {u : Ultrafilter I}
    {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac.{0}} [Tensor D] [Rows D] {R : Row.Limit u C D}
    {S : ∀ i, LMS (C i)} {T : LMS D}
    {a : ∀ i, Row (C i)} {A : Row D}
    {xs : ∀ i, S i (a i)} {x : T A} {ha : R.Rep a A}

theorem Gauge.tame {g : Gauge} (h : ∀ᶠ i in u, g.Fits (xs i)) :
    BT.Tame u xs where
  bounded := ⟨_, h.mono fun _ hi => hi.norm⟩
  tails ε hε := by
    refine ⟨g.cutoff (ε/2), g.cutoff_nonneg _, ?_⟩
    filter_upwards [h] with i hi
    have he := hi.tail (ε/2) (half_pos hε) 0
    rw [pow_zero, Real.sqrt_one, mul_one, mul_one] at he
    exact he.trans_lt (half_lt_self hε)

theorem VLimit.fits (L : VLimit R S T) (hx : (L.row ha).Rep xs x)
    {g : Gauge} (h : ∀ᶠ i in u, g.Fits (xs i)) : g.Fits x where
  norm := hx.dist_le_of_ae_le (L.row ha).rep_zero (h.mono fun _ hi => hi.norm)
  tail ε hε k := by
    have hd := L.rep_dyadic hx k
    have ht : 0 ≤ g.cutoff ε * √(2 ^ k) :=
      mul_nonneg (g.cutoff_nonneg _) (Real.sqrt_nonneg _)
    have hz := (L.row (row_dyadic ha k)).rep_zero
    rw [← dist_chop_self _ _ ht]
    apply (hd.chop hz _).dist_le_of_ae_le hz
    filter_upwards [h] with i hi
    rw [dist_chop_self _ _ ht]
    exact hi.tail ε hε k

end OAI.NumberTheory.Langlands.LMS
