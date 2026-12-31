module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle.ShuttleCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FuelChain

/-!
Final shift by a prescribed diagonal tax. Transferring A-only fuel
identities, including finite energy at a positive definite test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Entangle AlignCal
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} {σ J : Type} [Fintype σ] [Fintype J]
variable {X : σ → C} {r : Roots S w X}

namespace Shuttle

variable {i : w.pos ↪ J} {H : Shuttle r J} {R : RawB r.sheet J}

open scoped ENNReal

private theorem chain {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (c : Chart L J) {n} (F : FlagChain L n) (hf : c.IsGrade F)
    {x} (hx : x ∈ tests J) (t : ℝ) :
    (F.chainFuel c.reg (fun u => c.d x u + t * rk u) : EReal) =
      ↑(c.gW F x) + ↑(2*(t * c.deg ⊤ x) + F.normSq (fun _ => t)) := by
  have add (u) : t * rk u = F.bonus (fun _ => t) u := by
    simp [FlagChain.bonus,F.readout_const]
  simp_rw [add]
  rw [F.chainFuel_add_bonus (c.goodRaw hx) hf,F.readout_const]
  simp [Chart.gW,Chart.d,c.deg_bot]

variable (i : w.pos ↪ J) (q : w.pos → ℝ)

def tax : Test J →ₗ[ℝ] ℝ where
  toFun x := ∑ j, q j * x 0 (i j) (i j)
  map_add' := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp [Finset.mul_sum,mul_left_comm]

omit [Fintype J] in
lemma tax_sym x : tax i q (sym x) = tax i q x := by
  apply Finset.sum_congr rfl
  intros
  simp [sym_apply]
  left
  ring

omit [Fintype J] in
lemma tax_b (v) : tax i q (probe 1 v) = 0 := by
  simp [tax,probe_apply]

omit [Fintype J] in
lemma tax_bill (g : M.Sq w.pos) t v :
    bill M q g t (v ∘ i) =
      M.eval g (M.square (fun j => v (i j) • 1)) + tax i q (probe 0 v) * t := by
  simp [bill,tax,probe_apply,sq,Function.comp]
  exact Or.inl rfl

def result (H : Shuttle r J) (R : RawB r.sheet J)
    (i : w.pos ↪ J) (q : w.pos → ℝ) :=
  Lift.raise (H.core R) (coeff M) (tax i q) (tax_sym i q)

variable {i q}

lemma result_deg (u x) :
    (H.result R i q).chart.deg u x = (H.a.plus R.b).deg u x + tax i q x * rk u :=
  Lift.deg_raise _ _ _ _ _ _

section

variable (j : Joined H.a R.b R.D (coeff M) (H.e R))
variable {n} {F : FlagChain (Sb (bipro X)) n}
  (hf : (H.result R i q).chart.Good F)
include j hf

private lemma payment {x} (hx : x ∈ tests J) :
    ((H.result R i q).chart.gW F (focus 0 x) : EReal) =
      ↑(H.a.gW F x) +
        ↑(2*(tax i q (focus 0 x) * (H.a.plus R.b).deg ⊤ (focus 0 x)) +
          F.normSq (fun _ => tax i q (focus 0 x))) := by

  have eq : (H.a.plus R.b).gW F (focus 0 x) = H.a.gW F x := by
    unfold Chart.gW FlagChain.chainFuel
    exact Finset.sum_congr rfl fun _ _ => j.cellA hx _ (hf.reg _) (hf.reg _)
  rw [← eq,← chain _ F (show (H.a.plus R.b).IsGrade F from hf.reg) (focus_mem _ hx)]
  unfold Chart.gW Chart.d
  simp_rw [result_deg]
  rfl

private lemma finite {x} (hx : x ∈ tests J) : H.a.gW F x ≠ ∞ := by
  have hc : ((H.result R i q).chart.gW F (focus 0 x) : EReal) ≠ ⊤ := by
    simpa using hf.finite _ (focus_mem 0 hx)
  intro h
  apply hc
  rw [payment j hf hx,h]
  rw [EReal.coe_ennreal_top,EReal.top_add_coe]

private lemma pay_match (ha : H.a.Only 0) (hb : R.b.Only 1) (v) :
    (H.result R i q).chart.gW F (probe 0 v) =
      F.chainFuel H.a.reg (fun u => H.a.d (probe 0 v) u + tax i q (probe 0 v) * rk u) := by
  have h := payment j hf (probe_mem 0 v)
  rw [Chart.plus_deg_zero ha hb (H.a.plus R.b).reg_top,focus_probe] at h
  rw [← chain H.a F (fun z => (hf.reg z).1) (probe_mem _ _)] at h
  exact_mod_cast h

end

namespace Ready

open CategoryTheory.Langlands

variable [TensorExact C]
variable (h : H.Ready i) (hr : r.Valid) (v : R.Valid)
include h hr v

lemma priceB {u} (hu : (H.result R i q).chart.reg u) v' :
    (H.result R i q).chart.deg u (probe 1 v') = R.b.deg u (probe 1 v') := by
  rw [result_deg,tax_b,zero_mul,add_zero]
  simpa using Chart.plus_deg_one h.onlyA (h.block v hr).only hu (probe 1 v')

variable [Nonempty w.pos]

theorem glued (j : Joined H.a R.b R.D (coeff M) (H.e R)) (q : w.pos → ℝ) :
    Glued R i q (H.result R i q) where
  regular :=
    Lift.regular _ _ (h.regular hr v j) (h.total_sym v)
  reg u := by rw [← h.reg]; rfl
  left a y := by
    change H.total R a _ + tax i q _ = _
    have e := h.total_a v a (probe 0 y)
    rw [focus_probe] at e
    rw [e,tax_bill,← h.square,mul_one]
    rfl
  right a y := by
    change H.total R a _ + tax i q _ = _
    rw [tax_b,add_zero]
    simpa using h.total_b v a (probe 1 y)
  priceA {u} hu y := by
    have e := Chart.plus_deg_zero h.onlyA (h.block v hr).only hu (probe 0 y)
    rw [focus_probe] at e
    rw [result_deg,e,tax_bill,← h.square,h.price]
  priceB hu := h.priceB hr v hu
  priceD hu x :=
    ((h.block v hr).on x _ hu.2).trans <| congrArg _ (h.priceB hr v hu _).symm
  cellD x {_ _} h' hu hv := by
    unfold Chart.d
    simp_rw [result_deg,probeB,tax_b,zero_mul,add_zero]
    exact j.cellD x h' hu hv

  widthA hf y := by
    simp_rw [tax_bill,← h.square,← h.price]
    rw [← h.reg]
    exact pay_match j hf h.onlyA (h.block v hr).only y
  sleeve {n F} hf hX := by
    have e : ∀ k, r.Regular (F.cut k) := by
      rw [← h.reg]; exact fun k => (hf.reg k).1
    refine ⟨hr.sheet,hX,e,?_⟩
    obtain ⟨x,hx⟩ := (tests_cone J).thick
    refine ⟨_,h.pd hx,?_⟩
    change F.chainFuel r.Regular (fun u => M.eval (r.g u) (H.ξ x)) ≠ _
    simp_rw [← h.price]
    rw [← h.reg]
    exact finite j hf (interior_subset hx)
