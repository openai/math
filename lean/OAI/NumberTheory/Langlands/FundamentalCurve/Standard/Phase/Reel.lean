module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
public import OAI.NumberTheory.Langlands.AF.ScalesBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Coupon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Projection reels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
variable {R S : Arith} {X : R.Bundle}

/-- A cheap Boolean reel. Everything indexed by thin events only;
no completeness assumptions. -/
structure Reel (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (X : R.Bundle) where
  proj (e : Set G) : Mor X.gen X.gen
  rat {e} : Thin e → X.Rat X (proj e)
  inter {e d} : Thin e → Thin d → proj e ≫ₐ proj d = proj (e ∩ d)
  compl {e} : Thin e → proj eᶜ = aid _ - proj e
  law {e} : Thin e → (len _).rk (proj e) = (haarProb G).real e * len _ X.gen
  economy (q : LieQuotient G) (M : ThinMesh q.G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∃ c : Fin (M.N n) → ℝ,
      (∀ i, 0 ≤ c i ∧ Coupon X (proj (q.proj ⁻¹' M.cell n i)) (c i)) ∧
      ∑ i, c i ≤ K * (n+1)

namespace Reel

open CategoryTheory.Langlands

variable (r : Reel G X)
lemma idem {e} (h : Thin e) : r.proj e ≫ₐ r.proj e = r.proj e := by
  rw [r.inter h h,Set.inter_self]

lemma empty : r.proj ∅ = 0 := by
  have := r.inter Thin.empty Thin.empty.compl
  rwa [r.compl Thin.empty, Mor.seq_sub, Mor.seq_aid, r.idem Thin.empty,sub_self,
    Set.inter_compl_self,eq_comm] at this

lemma univ : r.proj Set.univ = aid _ := by simpa [r.empty] using r.compl Thin.empty

lemma budget (q : LieQuotient G) (M : ThinMesh q.G) n :
    ∑ i, (len _).rk (r.proj (q.proj ⁻¹' M.cell n i)) = len _ X.gen := by
  have t i := (Through.of q (M.thin n i).hasThinBoundary).thin
  simp_rw [fun i => r.law (t i)]
  rw [← Finset.sum_mul,← measureReal_iUnion_fintype ?_ (fun i => (t i).measurableSet),
    ← Set.preimage_iUnion,M.cover,Set.preimage_univ,probReal_univ,one_mul]
  exact fun i j h => (M.pairwise n h).preimage _
/-- Tensor a spectator. -/
def pad (Y : R.Bundle) : Reel G (X.tensor Y) where
  proj e := r.proj e ⊗ₐ aid _
  rat h := (r.rat h).tensor Y.rat_aid
  inter h g := ((tRight Y.gen).map_seq ..).symm.trans
    (congrArg (tRight Y.gen).map (r.inter h g))
  compl h := by
    rw [r.compl h]
    change (tRight Y.gen).map _ = _
    rw [AF.map_sub,AF.map_aid]
    rfl
  law h := by
    let t := tRight_scales Y.gen
    change (len _).rk ((tRight Y.gen).map _) = _ * len _ ((tRight Y.gen) X.gen)
    rw [t.len_mul,t.rk_mul,r.law h,mul_left_comm]
  economy q M := by
    obtain ⟨K,k,h⟩ := r.economy q M
    have a := mul_nonneg ((len _).nonneg X.gen) (abs_nonneg Y.deg)
    have y := (len _).nonneg Y.gen
    refine ⟨_,add_nonneg a (mul_nonneg k y),fun n => ?_⟩
    obtain ⟨c,v,s⟩ := h n
    refine ⟨fun i => _ + c i * (len _).rk (aid Y.gen),fun i =>
      ⟨?_, (v i).2.tensor ((Coupon.aid Y).mono (le_abs_self _))⟩,?_⟩
    · exact add_nonneg (mul_nonneg ((len _).rk_nonneg _) (abs_nonneg _))
        (mul_nonneg (v i).1 ((len _).rk_nonneg _))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,r.budget, ← Finset.sum_mul,
      (len _).rk_aid,add_mul,mul_right_comm K]
    exact add_le_add (le_mul_of_one_le_right a (by simp)) (mul_le_mul_of_nonneg_right s y)
variable (m : Arith.AddMap R S)
variable {d : ℝ} (d₀ : 0 ≤ d) (deg : ∀ Z, (m.bundle Z).deg = d * Z.deg)

include d₀ deg in
lemma rebate {p c} (l : Coupon X p c) : Coupon (m.bundle X) (m.g.map p) (d*c) := by
  obtain ⟨Y,f,g,t,rfl,a⟩ := l
  refine ⟨m.bundle Y,m.c.map f,m.g.map g,?_,?_,?_⟩
  · rw [m.bundle_map,← m.g.map_seq,t,m.g.map_aid]; rfl
  · rw [m.bundle_map,m.g.map_seq]
  · rw [deg]; exact mul_le_mul_of_nonneg_left a d₀

include d₀ deg in
def transfer {a} (s : m.g.Scales a) : Reel G (m.bundle X) where
  proj e := m.g.map (r.proj e)
  rat h := m.rat (r.rat h)
  inter h g := by rw [← m.g.map_seq,r.inter h g]
  compl h := by rw [r.compl h,m.g.map_sub,m.g.map_aid]; rfl
  law h := by
    change _ = _ * len _ (m.g X.gen)
    rw [s.len_mul,s.rk_mul,r.law h,mul_left_comm]
  economy q M := by
    obtain ⟨K,k,h⟩ := r.economy q M
    refine ⟨_,mul_nonneg d₀ k,fun n => ?_⟩
    obtain ⟨c,v,t⟩ := h n
    refine ⟨_,fun i => ⟨mul_nonneg d₀ (v i).1,rebate m d₀ deg (v i).2⟩,?_⟩
    rw [← Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left t d₀
end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
