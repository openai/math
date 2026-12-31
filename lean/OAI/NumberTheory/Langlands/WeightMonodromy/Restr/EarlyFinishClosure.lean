module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.EarlyFinish
public import OAI.NumberTheory.Langlands.AR.UltraAPI
import OAI.NumberTheory.Langlands.EarlyPlaceLim

/-! # Kit limits via passive limits -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Filter
open scoped Topology

namespace EarlySeries

variable {V A G I Ω J : Type} [Fintype A] {n : I → ℝ} {e : V → I}
    {U : UFrame J} {r : ℝ} {W : World V A G} {P : V → PhaseData G} {B : Budget G}
    {L : Panel.Law Ω} {Z : J → AR.Ladder n Ω} {K : ∀ i, Kit ((Z i).R 0) e A G}
    (h : EarlySeries U r W P B L Z K)

lemma inv_pos (_h : EarlySeries U r W P B L Z K) : 0 < r⁻¹ :=
  inv_pos_of_pos _h.pos

@[implicit_reducible]
def seq : AR.LadderSeries n Ω J :=
  ⟨U, fun _ => r⁻¹, fun _ => h.inv_pos, Z, L, fun i => (h.good i).nonpos⟩

include h
lemma len_row x : ∀ᶠ i in U.f,
    r⁻¹ * len _ (((Z i).R 0).gen ((K i).row x)) = max (width x) 0 := by
  filter_upwards [h.valid.len_row x] with i hi
  rw [hi, inv_mul_cancel_left₀ h.pos.ne']

lemma admissible (x) : (h.seq.level 0).Admit (fun i => (K i).row x) :=
  ⟨⟨_, (h.len_row x).mono fun _ hi => hi.le⟩, tendsto_const_nhds.congr
    (fun i => (mul_eq_zero_of_right _ (((h.good i).flat 0).d_top _)).symm)⟩

def row x := (h.seq.level 0).row _ (h.admissible x)

variable [Serre.Available.{0}] [U.CI] [AR.UltraAPI]

local instance : h.seq.U.CI := inferInstanceAs U.CI

abbrev ladder : AR.Ladder n Ω := h.seq.ultra.ladder

abbrev trace x : AR.TraceLadder U (fun _ => r⁻¹) Z (fun i => (K i).row x) h.ladder (h.row x) :=
  h.seq.ultra.trace (h.row x)

@[implicit_reducible]
def kit : Kit (h.ladder.R 0) e A G where
  row := h.row
  shrink x y := (h.seq.level 0).arrow _ _ (fun i => (K i).shrink x y)
  jets v :=
    let q := (h.valid.basic v).ultra h.inv_pos
    ⟨q.jet, q.send, q.emit⟩
  mark x w J := (h.trace x).base.gen (fun i => (K i).mark x w J)

theorem emit x v s w J a b :
    (((h.kit.loc v).emit s w J x).seg a b).range =
      (h.trace x).base.win (e v) a b (fun i => ((((K i).loc v).emit s w J x).seg a b).range) :=
  (ULPlan.sub_range _ _ _ _).symm.trans (h.seq.ultra.base_win ..).symm

theorem kitValid : h.kit.Valid W (h.ladder.clock 0) where
  injective := h.valid.injective
  weights := h.valid.weights
  len_row {x} hx := by
    refine tendsto_nhds_unique (U.rankScale_len _ _ _ _) (tendsto_const_nhds.congr' ?_)
    exact (h.len_row x).mono fun _ hi => (hi.trans (max_eq_left hx)).symm
  basic v := by
    rw [← inv_mul_cancel₀ h.pos.ne']
    exact (h.valid.basic v).basic h.inv_pos
  ordinary {v} hv := by
    rw [← inv_mul_cancel₀ h.pos.ne']
    exact (h.valid.basic v).ordinary h.inv_pos (h.valid.ordinary hv)
  move v {x} hx {s w J} hs _ _ t a b := by
    rw [emit, emit]
    refine ((h.trace x).base_clock ..).symm.trans ?_
    exact ((h.trace x).base.win ..).congr (h.valid.move v hx hs w J t a b)
  marker v {x} hx {w J} _ _ a b := by
    rw [emit]
    exact (((h.trace x).base.win ..).mono (h.valid.marker v hx w J a b)).trans
      ((h.trace x).base.sp ..).le

theorem kitWild (v : V) : (h.kit.loc v).Wild W v (P v) 1 := by
  rw [← inv_mul_cancel₀ h.pos.ne']
  exact (h.valid.basic v).wild h.inv_pos (h.wild v)

omit h [Serre.Available] [AR.UltraAPI] in
theorem neg_add_le (x : EReal) (a b : ℝ) : -x + a ≤ b ↔ (a-b : ℝ) ≤ x := by
  induction x <;> simp [sub_eq_add_neg]
  norm_cast
  constructor <;> intro <;> linarith

theorem pass (x) (d T u : ℝ) (y m : ∀ i, Sb (((Z i).R 0).gen ((K i).row x)))
    (hy : ∀ᶠ i in U.f,
      -((Z i).R 0).d ((K i).row x) (y i) +
        ((d * rk (y i) + T * (rk (y i ⊔ m i) - rk (y i)) : ℝ) : EReal) ≤
      (r * u : ℝ)) :
    let Y := (h.trace x).base.gen y
    let M := (h.trace x).base.gen m;
    -(h.ladder.R 0).d (h.row x) Y +
      ((d * rk Y + T * (rk (Y ⊔ M) - rk Y) : ℝ) : EReal) ≤ u := by
  dsimp only
  rw [neg_add_le, ← SupHomClass.map_sup]
  have tY := (h.trace x).base.gen.tendsto_rk y
  have tS := (h.trace x).base.gen.tendsto_rk (y ⊔ m)
  let D i := ((Z i).R 0).d ((K i).row x) (y i)
  let D' i := ((r⁻¹ : ℝ) : EReal) * D i
  have hd : Tendsto D' U.f (𝓝 (U.ultra.map D').lim) :=
    (U.ultra.map D').le_nhds_lim
  refine le_trans ?_ ((h.trace x).base.bound y hd)
  have hl := (tY.const_mul d).add ((tS.sub tY).const_mul T)
  refine le_of_tendsto_of_tendsto (EReal.tendsto_coe.mpr (hl.sub_const u)) hd (hy.mono ?_)
  intro i hi
  rw [neg_add_le] at hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (EReal.coe_nonneg.mpr h.inv_pos.le))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_sub r⁻¹ _ (r * u),
    inv_mul_cancel_left₀ h.pos.ne', Pi.sup_apply]
  exact le_of_eq (by ring)

theorem kitBounded : h.kit.Bounded W B := by
  intro x hx d T w hd hT hw J hJ err he ε hε
  obtain ⟨y, hy⟩ := U.eventually_exists.mp (h.bounded hx hd hT hw hJ he hε)
  exact ⟨(h.trace x).base.gen y, h.pass x d T _ y (fun i => (K i).mark x w J) hy⟩

def build : h.Finish where
  ladder := h.ladder
  kit := h.kit
  good := h.seq.ultra.good
  valid := h.kitValid
  wild := h.kitWild
  bounded := h.kitBounded
  trace := h.trace
  emit := h.emit

end EarlySeries

public theorem earlyFinishThm [Serre.Available.{0}] [AR.UltraAPI] : EarlyFinishThm := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨h.build⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
