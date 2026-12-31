module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Jet
public import OAI.NumberTheory.Langlands.LatticeModifications.Query

/-!
# Year billing of a point jet

An assay on a generic-fibre cut at one year. In eras we want solutions to
the `Strong` tests (directions dual to coupons), of minimal rank. This file
records the corresponding unary query. It is suited to lags: arbitrary
choices of actual generic-fibre representatives can be used since a lag
solves after all the raw-year costs (smallest positive scales included).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter Topology Query

variable [GenericSeed.{0}]

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

structure PointBill (V : FB C) where
  mass : ℝ
  unit : ℝ
  offers : ℝ → Set (Sb (gen C V))
  target : ℝ → ℝ

def PointBill.query {V : FB C} (b : PointBill V) (v : ℝ) : Query (Sb (gen C V)) :=
  fun n k =>
    (∀ᶠ D in atTop, ∀ s ∈ b.offers D, gap (genRed (v * D) s) (genRed _ k) ≤
      toll n * b.mass * D) ∧
    rk k ≤ (b.target v + toll n) * b.unit

end

namespace PointBill

variable {I : Type*} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V : ∀ i, FB (C i)}

def job (b : ∀ i, PointBill (V i)) (r : ℝ → ℝ) : PointJob C V :=
  ⟨fun i => (b i).mass, fun i => (b i).unit, fun i => (b i).offers, r⟩


structure Now (U : UFrame I) (b : ∀ i, PointBill (V i)) (r : ℝ → ℝ) (v : ℝ) : Prop where
  positive : (job b r).Positive U
  target : Tendsto (fun i => (b i).target v) U.f (𝓝 (r v))

variable {U : UFrame I} {b : ∀ i, PointBill (V i)} {r : ℝ → ℝ} {v : ℝ}
  {k : ∀ i, Sb (gen _ (V i))}

lemma Now.pos (h : Now U b r v) : ∀ᶠ i in U.f, 0 < (b i).mass ∧ 0 < (b i).unit := h.positive

theorem Now.accept (h : Now U b r v) {η : ℝ}
    (s : (job b r).Strong U v k) (t : (job b r).Small U v k η) (n : ℕ) (hn : η < toll n) :
    ∀ᶠ i in U.f, (b i).query v n (k i) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 0 < toll n - η from sub_pos.mpr hn)
  have l : r v + η + a - toll n < r v := by linarith
  filter_upwards [h.pos, s _ (toll_pos n), t _ ha, h.target.eventually (lt_mem_nhds l)]
    with i pp hh kk ii
  exact ⟨hh, le_trans kk (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp ii.le) pp.2.le)⟩


theorem Now.pass_iff (h : Now U b r v) :
    Pass U.f (fun i => (b i).query v) k ↔
      (job b r).Strong U v k ∧ (job b r).Small U v k 0 := by
  refine ⟨fun p => ⟨?_,?_⟩, fun ⟨s,t⟩ n => h.accept s t n (toll_pos n)⟩
  · intro ε he
    obtain ⟨n,_,hn⟩ := exists_toll_lt he 0
    filter_upwards [h.pos,p n] with i pi hi
    filter_upwards [eventually_ge_atTop 0, hi.1] with D hd hg
    exact fun s hs => le_trans (hg s hs) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn.le pi.1.le) hd)
  · intro ε he
    obtain ⟨n,_,hn⟩ := exists_toll_lt he 0
    have l : r v < r v + 0 + ε - toll n := by linarith
    filter_upwards [h.pos, p n, h.target.eventually (gt_mem_nhds l)] with i pi hi ii
    exact le_trans hi.2 (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp ii.le) pi.2.le)

end PointBill
end OAI.NumberTheory.Langlands.LatticeModifications

