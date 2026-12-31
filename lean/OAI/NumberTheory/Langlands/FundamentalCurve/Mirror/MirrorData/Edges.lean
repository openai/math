module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceAPI
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# One-probe deterministic inequalities for graph edges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random
open Filter Topology
open scoped NNReal

variable {T L K V : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]


/-- Lawful instrument. -/
structure Live (I : Instrument T L K) : Prop where
  good : I.Good
  law : I.Law

omit [CutOK L] in
/-- A cut budget in a finitely tightened probe. -/
theorem Live.pay {I : Instrument T L K} (h : Live I) (k : K) (Y Z : T → L)
    {J : Type} [Fintype J] (e : J ↪ T) (hoff : ∀ x, x ∉ Set.range e → Y x ≤ Z x) :
    I.mass k Y ≤ I.mass k Z + ∑ j, gap (I.read k Y (e j)) (Z (e j)) := by
  have hy := h.law.charge k Y Z (Finset.univ.map e) (by
    intro x hx
    apply hoff x
    rintro ⟨j,rfl⟩
    exact hx (by simp))
  rwa [Finset.sum_map] at hy


namespace Live

variable {I : Instrument T L K} (h : Live I)
include h

/-- Impose zero at any given points. -/
theorem zeroes (k : K) (Y : T → L) {J : Type} [Fintype J] (e : J ↪ T) :
    ∃ Z ≤ Y, (∀ j, Z (e j) = ⊥) ∧
      I.mass k Y ≤ I.mass k Z + ∑ j, rk (I.read k Y (e j)) := by
  classical
  let Z (x) := if x ∈ Set.range e then ⊥ else Y x
  have he (j) : Z (e j) = ⊥ := by simp [Z]
  refine ⟨Z,fun x => ?_,he,?_⟩
  · unfold Z; split <;> simp
  simpa [gap, he] using h.pay k Y Z e (fun x hx => by unfold Z; rw [ite_eq_right hx])

theorem detects {k : K} {Y : T → L} (hm : I.mass k Y ≤ 0) (x : T) :
    I.read k Y x = ⊥ := by
  have hy := h.good.mass_mono k (bot_le (a := set Y x ⊥))
  rw [h.good.mass_bot, h.good.mass_set k Y x ⊥ bot_le, inf_bot_eq, rk_bot] at hy
  exact (eq_of_le_of_rk_ge bot_le (by rw [rk_bot]; linarith)).symm

theorem interval {J : Type} [Fintype J] (e : J ↪ T) {Y : T → L}
    (he : ∀ j, Y (e j) = ⊥) {k : K} {a : ℝ}
    (ha : ∀ u, I.degree u ≤ ↑(a + ((Fintype.card J : ℝ) - I.wt k - 1) * rk u)) :
    I.mass k Y ≤ a := by
  have hs : ∀ x ∈ Finset.univ.map e, Y x ≤ ⊥ := by
    intro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hx
    exact (he j).le
  have hy := h.law.interval k Y (a := ⊥) le_top (by simp) (fun _ => le_top) _ hs a
    (fun u _ _ => by simpa using ha u)
  change _ ≤ a + I.mass k ⊥ at hy
  rwa [h.good.mass_bot, add_zero] at hy

end Live

section Slopes

variable (M : MirrorData L V) (x : V)

/-- Whole-cut slope bound. -/
def High (a : ℝ) : Prop :=
  ∀ u, M.d x u ≤ ↑(M.val x ⊤ + a * (rk (⊤ : L) - rk u))

/-- Empty-cut slope bound. -/
def Low (a : ℝ) : Prop :=
  ∀ u, M.d x u ≤ ↑(a * rk u)


private theorem envelope (D : Degree L) (t : ℝ) (u : L) :
    D u ≤ ↑(D.profit t + t * rk u) := by
  rw [← Degree.net_zero, D.net_shift 0 t, sub_zero, EReal.coe_add]
  exact add_le_add (D.net_le_profit t u) le_rfl

variable [AddCommGroup V] {M}

theorem Basic.high (h : M.Basic) :
    ∀ᶠ a in atTop, M.High x a := by
  obtain ⟨l,r,hl,-⟩ := h.bounded x
  filter_upwards [eventually_ge_atTop (-l)] with a ha u
  have hp : (M.d x).hn.ge (-a) = ⊤ := by
    simpa [show -a ≤ l by linarith] using hl (-a)
  have he := ((M.d x).opt_hn_ge (-a)).degree_eq
  rw [hp, ← M.val_eq ((M.d x).top_ne_bot), EReal.coe_eq_coe_iff] at he
  rw [he]
  convert envelope (M.d x) (-a) u using 2
  ring

theorem Basic.low (h : M.Basic) :
    ∀ᶠ a in atTop, M.Low x a := by
  obtain ⟨l,r,-,hr⟩ := h.bounded x
  filter_upwards [eventually_gt_atTop r] with a ha u
  have hp : (M.d x).hn.ge a = ⊥ := by simpa [ha.not_ge] using hr a
  have he : (M.d x).profit a = 0 := by
    rw [← EReal.coe_eq_coe_iff, ← (M.d x).net_hn_ge, hp, Degree.net_bot, EReal.coe_zero]
  simpa [he] using envelope (M.d x) a u

end Slopes

/-- Lawful instrument with precise scale. -/
structure Sized (M : MirrorData L V) (N : ℝ≥0) (x : V)
    (I : Instrument T L K) extends Live I where
  degree : I.degree = N • M.d x

namespace Sized

variable {M : MirrorData L V} {N : ℝ≥0} {x : V} {I : Instrument T L K}
  (h : M.Sized N x I)
include h

omit [CutOK L] in
theorem lower (k : K) {u : L} (hu : M.d x u ≠ ⊥) :
    N * M.val x u + I.wt k * rk u ≤ I.mass k (fun _ => u) := by
  rw [← le_sub_iff_add_le, ← EReal.coe_le_coe_iff, EReal.coe_mul, M.val_eq hu,
    ← Degree.smul_apply, ← h.degree]
  exact h.law.degree_le k u

omit [CutOK L] in
theorem deg_le {u : L} {b : ℝ} (hb : M.d x u ≤ b) :
    I.degree u ≤ ↑((N : ℝ)*b) := by
  rw [h.degree, Degree.smul_apply, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr N.2)

variable {a : ℝ} {J : Type} [Fintype J] {k : K}

theorem trace_zero (e : J ↪ T) {Y : T → L} (he : ∀ j, Y (e j) = ⊥)
    (ha : M.Low x a) (hw : N * a + I.wt k + 1 ≤ (Fintype.card J : ℝ)) (t : T) :
    I.read k Y t = ⊥ := by
  refine h.toLive.detects (h.toLive.interval e he ?_) t
  intro u
  refine (h.deg_le (ha u)).trans (EReal.coe_le_coe ?_)
  rw [zero_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hw]) (rk_nonneg u)

theorem wide (ha : M.High x a) (e : J ↪ T) (Y : T → L) {b : ℝ}
    (wide : (N : ℝ)*a ≤ b) (hw : (I.wt k : ℝ) = b + Fintype.card J) :
    I.mass k Y ≤ N * M.val x ⊤ + b * rk (⊤ : L) + rk (⊤ : L) +
      ∑ j, rk (Y (e j)) := by
  obtain ⟨Z,-,he,hz⟩ := h.toLive.zeroes k Y e
  apply hz.trans
  refine add_le_add (h.toLive.interval e he ?_)
    (Finset.sum_le_sum fun j _ => rk_mono (h.good.read_le _ _ _))
  intro u
  refine (h.deg_le (ha u)).trans (EReal.coe_le_coe ?_)
  rw [hw]
  linarith only [mul_nonneg
    (show 0 ≤ b + 1 - N * a by linarith only [wide])
    (sub_nonneg.mpr (rk_mono (le_top (a := u))))]

theorem cost (ha : M.High x a) (e : J ↪ T) (Y : T → L) {b : ℝ}
    (wide : (N : ℝ)*a ≤ b) (hw : (I.wt k : ℝ) = b + Fintype.card J)
    {u : L} (hu : M.d x u ≠ ⊥) :
    I.mass k Y - I.mass k (Y ⊓ fun _ => u) ≤
      ((N * M.val x ⊤ + b * rk (⊤ : L) + ∑ j, rk (u ⊔ Y (e j))) -
        (N * M.val x u + I.wt k * rk u)) + rk (⊤ : L) := by
  let q : T → L := fun _ => u
  have low : _ ≤ I.mass k q := h.lower k hu
  have up := h.wide ha e (q ⊔ Y) wide hw
  simp only [Pi.sup_apply] at up
  have sp := h.good.mass_super k q Y
  rw [inf_comm] at sp
  dsimp [q] at up sp low
  linarith only [up, sp, low]

end Sized

theorem Realizes.sized [Random.API] [Infinite T] [AddCommGroup V]
    {M : MirrorData L V} {I : V → ℕ → Instrument T L K} (h : M.Realizes I)
    (x : V) :
    ∀ᶠ n : ℕ in atTop, M.Sized ((n : ℝ≥0)^2) x (I x n) := by
  filter_upwards [(h.probes x).eventually_good, (h.probes x).eventually_degree] with n g d
  exact ⟨⟨g, API.law h.torsion g⟩, d⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
