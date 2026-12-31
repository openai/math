module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Burden
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Localized

/-!
# The relative degree bound on any two plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac
open Filter Topology TimeGroup

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "col" => AF.sub (tLeft C.gen)
local notation "cyl" => AF.sub (tRight (Bundle.gen (r.S B w)))
local notation "J" => r.arrayJet B w C Y

variable [Ambient R] {a b c u v : (r.S B w).Cut}
local notation "layer" x:arg y:arg => grCut (col x) (col y) J

variable {h} [TiltAPI]

lemma penalty (x : h.Plate a) (y : h.Plate b) (ab : a ≤ b) (Z : C.Cut)
    {n : ℝ} (hn : 0 ≤ n) :
    h.burden a b ≤
      n * dist (layer a b) (grCut (col a) (col b) (cyl Z)) +
      ((rk b - rk a) * C.degree.reg n Z - (r.M B w b - r.M B w a) * C.rd Y) := by
  obtain ⟨g,eq⟩ := cap x y ab
  have pen : Penalty C Z Z n 0 (C.degree.reg n Z) 0 := by
    refine ⟨hn, le_rfl, fun d => ?_⟩
    rw [zero_mul, zero_mul, add_zero, add_zero, add_comm]
    exact C.degree.le_reg_add hn Z d
  have t := ((TiltAPI.tiltLaws C (S₀) a b).bound g pen).2 eq
  rw [← (x.grade y).coe_rd, ← x.den.coe_rd, ← EReal.coe_sub, EReal.coe_le_coe_iff] at t
  unfold burden
  unfold cylGrade at t
  unfold Bundle.rd at *
  linarith only [t]

private def bill (_ : r.Player C Y) (p q u v : (S₀).Cut) (ε : ℝ) :=
  ((rk v - rk u) + (rk q - rk p) * 2) * ε

omit [TiltAPI] in
lemma Plate.cut (A : h.Plate a) (D : h.Plate b) (x : h.Plate u) :
    h.Plate (grCut a b u) := (x.inf D).sup A

variable (A : h.Plate a) (D : h.Plate b)
include A D
local notation "g" => grCut a b

private lemma approx (j : ι) (z : TimeGroup G) {ε : ℝ} (pos : 0 < ε) :
    ∃ E ∈ 𝓝 z, MeasurableSet E ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ u v, h.Plate u → h.Plate v → u ≤ v → h.Step z E δ u v →
        h.burden (g u) (g v) ≤ h.bill (g u) (g v) u v ε := by
  let Z := h.model z
  let d := scale z * C.rd Y
  obtain ⟨n,hn,bd⟩ : ∃ n : ℝ, 0 < n ∧ C.degree.reg n Z ≤ d + ε := by
    refine Eventually.exists ((eventually_gt_atTop 0).and ?_)
    have t : C.degree Z < ((d + ε : ℝ) : EReal) := by
      rw [Bundle.degree_apply, ← (h.model_rat z).coe_rd, h.model_rd j, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ pos
    filter_upwards [(C.degree.tendsto_reg Z).eventually (ge_mem_nhds t)] with _ hx
    exact EReal.coe_le_coe_iff.mp hx

  let E := {x : TimeGroup G | d - ε < scale x * C.rd Y}
  have e : IsOpen E := isOpen_lt continuous_const (continuous_scale.mul continuous_const)
  refine ⟨E, e.mem_nhds (sub_lt_self d pos), e.measurableSet, ε / n, div_pos pos hn,
    fun u v x y uv s => ?_⟩
  obtain ⟨loc,dist⟩ := side A D x y uv s
  rw [← mul_div_assoc, le_div_iff₀' hn] at dist
  have le : g u ≤ g v := grCut_mono le_rfl le_rfl uv
  have m : (rk (g v) - rk (g u)) * (d - ε) ≤
      (r.M B w (g v) - r.M B w (g u)) * C.rd Y :=
    h.ready.bound_local (A.cut D x).splits (A.cut D y).splits le e.measurableSet loc
      (fun _ hz => le_of_lt hz)
  apply (penalty (A.cut D x) (A.cut D y) le Z hn.le).trans
  have o := mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr (rk_mono le))
  apply (add_le_add dist (sub_le_sub o m)).trans
  unfold bill
  exact le_of_eq (by ring)

lemma settle (ab : a ≤ b) : h.burden a b ≤ 0 := by
  have t : Tendsto (fun ε => h.bill a b ⊥ ⊤ ε) (𝓝[>] 0) (𝓝 0) := by
    unfold bill
    generalize ((rk (⊤ : (S₀).Cut) - rk (⊥ : (S₀).Cut)) + (rk b - rk a) * 2) = k
    conv_rhs => rw [← mul_zero k]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  refine ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun ε pos => ?_)
  suffices h.burden (g ⊥) (g ⊤) ≤ h.bill (g ⊥) (g ⊤) ⊥ ⊤ ε by
    simpa only [grCut, bot_inf_eq, top_inf_eq, bot_sup_eq, sup_eq_left.mpr ab] using this
  refine h.refine_plates (fun u v => h.burden (g u) (g v) ≤ h.bill (g u) (g v) u v ε)
    (by simp [burden_diag, bill]) ?_ (fun i z => approx A D i z pos)
  intro u v w x y z uv vw l n
  apply (burden_split (A.cut D x) (A.cut D y) (A.cut D z)
    (grCut_mono le_rfl le_rfl uv) (grCut_mono le_rfl le_rfl vw)).1.trans
  apply (add_le_add l n).trans
  unfold bill
  exact le_of_eq (by ring)

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
