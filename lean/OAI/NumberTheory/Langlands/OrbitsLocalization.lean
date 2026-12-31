module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shell
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-! Localization of the paid-reading inequality by amplifying a
test and separating the evaluation set. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HasBacking

open ArithmeticIntersections Arith Filter Set MeasureTheory Topology
open scoped Ac

variable {R : Arith} {a : R.C → ℝ} {A : Set (Point R)}
    (h : HasBacking a A)
include h

/-- Separation hypothesis: e.g. when all points in A are maximal,
K can be any compact set disjoint from A. -/
theorem localization {M : R.C} [IsTorsion M] {K : Set (Point R)}
    (hc : IsCompact K) (hd : ∀ x ∈ A, ∀ y ∈ K, ¬ x ≤ y) {L D : ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ (X Y : R.C) [IsBundle X] {f : Mor X Y}, f.Epic →
      (∀ y ∈ K, y Y ≤ ε * R.rk X) →
      R.deg (M ⊗ₒ Y) ≤ R.rk X * (L + ε * D)) :
    a M ≤ L := by
  obtain ⟨s, _, _, _, hp⟩ := PointTest.exists_short M
  have he (ε : ℝ) (hε : 0 < ε) :
      a M - ε * a s.tgt.obj ≤ L + ε * D := by
    obtain ⟨t,hi,lo⟩ := h.supported.separate hc h.compact
      (fun y hy x hx => x.exists_resp_lt (hd x hx y hy)) hε ε hε
    apply le_of_mul_le_mul_left _ t.pos
    calc
      _ ≤ a (M ⊗ₒ t.f.range.quot) := t.low_loss h.read h.spectator hp lo
      _ ≤ R.deg _ := h.paid _
      _ ≤ _ := hb ε hε _ _ t.f.range.proj_epic fun y hy => by
        rw [t.quot]
        exact mul_le_mul_of_nonneg_right (by linarith [hi y hy]) t.pos.le
  have u : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (u.mul_const _))
    (tendsto_const_nhds.add (u.mul_const _))
    (eventually_nhdsWithin_of_forall he)

end OAI.NumberTheory.Langlands.FundamentalCurve.HasBacking

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac

variable {R : Arith} [TotalOnKit R] (v : R.Place)

theorem Place.totalOn_compl {s : Set v.Eval} (hs : MeasurableSet s)
    (M) [IsTorsion M] :
    v.totalOn s M + v.totalOn sᶜ M = v.total M := by
  rw [← v.totalOn_univ, totalOn, totalOn, totalOn, ← mul_add,
    integral_add_compl hs (v.integrable_loss M), setIntegral_univ]

variable {ι : Type} {V : ι → R.Place}
    (hc : Pairwise (fun i j => (V i).Coprime (V j)))
include hc

theorem summable_totalOn (s : ∀ i, Set (V i).Eval) (M) [IsTorsion M] :
    Summable (fun i => (V i).totalOn (s i) M) :=
  .of_nonneg_of_le (fun i => ((V i).isBoundedSize_totalOn _).nonneg M)
    (fun i => (V i).totalOn_le ..) (summable_total hc M)

theorem budget_tensor [SlopeTensor R] {M Y} [IsTorsion M] {ε r : ℝ}
    (hε : 0 ≤ ε) (hr : 0 ≤ r) {s : ∀ i, Set (V i).Eval}
    (hs : ∀ i, MeasurableSet (s i))
    (ha : ∀ i (e : (V i).Eval), e.slope Y 0 ≤ r)
    (hb : ∀ i e, e ∉ s i → e.slope Y 0 ≤ ε * r) :
    R.deg (Y ⊗ₒ M) ≤ residual V (Y ⊗ₒ M) +
      (r * ∑' i, (V i).totalOn (s i) M) + (ε * r * ∑' i, (V i).total M) := by
  rw [residual, add_assoc, sub_add, le_sub_self_iff, sub_nonpos, ← tsum_mul_left,
    ← tsum_mul_left]
  have h := (summable_totalOn hc s M).mul_left r
  have k := (summable_total hc M).mul_left (ε*r)
  rw [← h.tsum_add k]
  refine (summable_total hc _).tsum_le_tsum (fun i => ?_) (h.add k)
  rw [← (V i).totalOn_compl (hs i)]
  refine add_le_add ((V i).totalOn_tensor_le _ (.of_forall (ha i))) ?_
  refine ((V i).totalOn_tensor_le _ (r := ε*r) ?_).trans
    (mul_le_mul_of_nonneg_left ((V i).totalOn_le _ _) (mul_nonneg hε hr))
  exact (ae_restrict_mem (hs i).compl).mono fun e he => hb i e he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HasBacking

open ArithmeticIntersections Arith Filter Set MeasureTheory Topology
open scoped Ac

variable {R S : Arith} {a : R.C → ℝ} {A : Set (Point R)}
    (h : HasBacking a A)
    [TotalOnKit S] [SlopeTensor S] [EvalPointKit S]
    (m : Map R S)
    {ι : Type} {V : ι → S.Place} (hv : Pairwise (fun i j => (V i).Coprime (V j)))
    {M : R.C} [IsTorsion M] {K : Set (Point R)}
    (hc : IsCompact K) (hd : ∀ x ∈ A, ∀ y ∈ K, ¬ x ≤ y)
    {s : ∀ i, Set (V i).Eval} (hs : ∀ i, MeasurableSet (s i))
    (hsK : ∀ i e, e ∉ s i → e.point.restrict m ∈ K)

omit [TotalOnKit S] [SlopeTensor S] [EvalPointKit S] in
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.raw_rk_c (X) : S.rk (m.c X) = R.rk X :=
  (S.rank_iso (m.fiber.app X)).trans (m.rank_eq _)

omit [TotalOnKit S] [SlopeTensor S] [EvalPointKit S] in
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.tor_c (X) [IsTorsion X] : IsTorsion (m.c X) :=
  S.rk_eq_zero.mp ((m.raw_rk_c _).trans (R.rk_eq_zero.mpr ‹_›))

include h hv hc hd hs hsK

theorem le_budget_aux {L D : ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ (X Y : R.C) [IsBundle X] {f : Mor X Y}, f.Epic →
      (∀ y ∈ K, y Y ≤ ε * R.rk X) →
      residual V (m.c (Y ⊗ₒ M)) ≤ R.rk X * (L + ε * D)) :
    a M ≤ L + ∑' i, (V i).totalOn (s i) (m.c M) := by
  have := m.tor_c M
  apply h.localization hc hd (D := D + ∑' i, (V i).total (m.c M))
  intro ε hε X Y iX f hf hY
  have hsl i (e : (V i).Eval) : e.slope (m.c Y) 0 ≤ R.rk X := by
    refine (e.slope_le_of_epic (m.exactC.map_epic hf) _).trans_eq ?_
    exact (e.slope_bundle (.of (m.c X)) _).trans (m.raw_rk_c X)
  have hu := budget_tensor hv (M := m.c M) hε.le (R.rk_nonneg X) hs hsl
    (fun i e he => by rw [← e.point_apply]; exact hY _ (hsK i e he))
  rw [(isBoundedSize_residual hv).iso (m.tc.mul Y M)] at hu
  rw [R.deg_iso (tBraid M Y), ← m.deg_eq, ← S.deg_iso (m.tc.mul Y M)]
  exact (hu.trans (add_le_add (add_le_add (hb ε hε X Y hf hY) le_rfl) le_rfl)).trans_eq
    (by ring)

theorem le_budget :
    a M ≤ residual V (m.c M) + ∑' i, (V i).totalOn (s i) (m.c M) := by
  have := m.tor_c M
  refine h.le_budget_aux m hv hc hd hs hsK (D := 0) ?_
  intro ε hε X Y iX f hf _
  have t := isBoundedSize_residual hv
  rw [← t.iso (m.tc.mul Y M)]
  calc
    _ ≤ residual V (m.c X ⊗ₒ m.c M) :=
      t.le_of_epic ((S.rightExact_right _).map_epic (m.exactC.map_epic hf))
    _ = _ := by rw [t.tensor_left, m.raw_rk_c, mul_zero, add_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.HasBacking
