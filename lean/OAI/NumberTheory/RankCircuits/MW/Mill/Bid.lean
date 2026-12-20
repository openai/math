/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Meets

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
open Tally Book Book.Label IPred
variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj}

namespace Mill

open scoped Bounds
set_option linter.unusedSectionVars false

variable (z : Mill B X)

/-- Local penalty in core against record `i`, sheet difference `j`. -/
def fee (i : z.I) (j : z.J) : X.Sub → G.R :=
  z.a.pen (z.edge i j) (z.opp i)

/-- Core degree less the sum of penalties. -/
def bid (U : X.Sub) : G.R :=
  z.a.d U - Scale.sum fun i => avg fun j => z.fee i j U

/-- Total per-length pricing. -/
def budget : G.R := z.M * avg z.r

/-- Bid surrogate using leakage. -/
def det (U : X.Sub) : G.R :=
  z.a.d U - z.M * avg fun i => z.r i * B.leak U (z.refCut i)

@[legal] theorem legal_fee : Legal z.fee := by unfold fee; legal
@[legal] theorem legal_bid : Legal z.bid := by unfold bid; legal
@[legal] theorem legal_det : Legal z.det := by unfold det; legal

variable [z.Good]


theorem budget_size : 0 ≤ z.budget ∧ z.budget ≼ₐ[z.b] 1 := by
  have le : 0 ≤ avg z.r := by focus_sum; intro; trop
  unfold budget
  trop only [le, avg_grow (fun i : z.I => (Good.r_cost i).2)]

namespace Bounds
attribute [scoped trop_trigger budget] budget_size
end Bounds

theorem bid_le_d (U) : z.bid U ≤ₐ[B.r] z.a.d U := by
  have := z.I_mod
  have h : 0 ≤ₐ[B.r] Scale.sum fun i => avg fun j => z.fee i j U := by
    focus_sum
    intro i
    focus_sum
    intro j
    exact pen_nn
  unfold bid
  trop

theorem bid_bot : z.bid ⊥ =ₐ[B.r] 0 := by
  have := z.I_mod
  unfold bid
  rw [d_bot]
  focus_sum
  intro i
  focus_sum
  intro j
  have : z.fee i j ⊥ =ₐ[B.r] 0 := pen_eq bot_le
  trop

theorem bid_top :
    z.bid ⊤ =ₐ[B.r] -(z.M * avg fun i => z.r i * (1 - B.len (z.A i))) := by
  have := z.I_mod
  rw [← z.mass' (fun i => z.r i * (1 - B.len (z.A i)))]
  have e : (Scale.sum fun i => avg fun j => z.fee i j ⊤) =ₐ[B.r]
      Scale.sum fun i => z.r i * (1 - B.len (z.A i)) / z.T := by
    focus_sum
    intro i
    focus_sum
    intro j
    rw [mul_div_right_comm, ← Good.opp_len, ← Good.len z]
    exact (Good.drop i j).pen_cost (Good.opp_cheap i) z.base.top le_top
  unfold bid
  trop only [e,Good.d_top (z:=z)]


/-- Fee upper slope on the whole cut. -/
theorem bid_slope {U} (u : z.a.Cheap U) :
    z.bid U ≤ₐ[B.r] z.bid ⊤ + z.budget * (1 - B.len U) := by
  have := z.I_mod
  have e :
      (Scale.sum fun i => avg fun j => z.fee i j ⊤) - (Scale.sum fun i => avg fun j => z.fee i j U)
      ≤ₐ[B.r] z.budget * (1 - B.len U) := by
    unfold budget
    rw [← z.mass' z.r]
    focus_sum
    intro i
    focus_sum
    intro j
    have h := (Good.drop i j).lip (z.opp i) z.base.top u
    rw [leak_inf, top_inf_eq, Good.len z] at h
    exact h
  unfold bid
  trop only [e,Good.d_upper (z:=z) U,Good.d_top (z:=z)]

/-! ## Supermodularity -/

open Ticket

private theorem gap {R : C.Obj} (U V P Q D E : B.Ticket R)
    (u : U ≤ Q) (v : V ≤ Q) (s : P ≤ U) (t : P ≤ V) (d : E ≤ D) :
    P.m D + Q.m D - (U.m D + V.m D) ≤ₐ[B.r] Q.m (U ⊔ V ⊔ E) := by
  trop only [Ticket.split (supLE u v) D,
    diminish Q (lub (le_refl (U ⊔ V)) d), chain U V D,
    diminish U (lub t (le_refl D)), Ticket.split s D]


theorem bid_super {U V} (u : z.a.Cheap U) (v : z.a.Cheap V) :
    z.bid U + z.bid V ≤ₐ[B.r] z.bid (U ⊓ V) + z.bid (U ⊔ V) := by
  have := z.I_mod
  unfold bid
  focus_sum +swap [avg (I := z.J)]
  intro j
  have e :
      Scale.sum (fun i => z.fee i j (U ⊓ V)) + Scale.sum (fun i => z.fee i j (U ⊔ V)) -
        (Scale.sum (fun i => z.fee i j U) + Scale.sum (fun i => z.fee i j V))
      ≤ₐ[B.r]
      Scale.sum (fun i => (z.a.cut (U ⊔ V)).m
        (z.a.cut U ⊔ z.a.cut V ⊔ (z.edge i j).cut ⊤)) := by
    focus_sum
    intro i
    exact gap _ _ _ _ _ _ (z.a.cut_mono le_sup_left) (z.a.cut_mono le_sup_right)
      (z.a.cut_mono inf_le_left) (z.a.cut_mono inf_le_right) sub₂
  trop only [e,Good.batch_records (z:=z) (fun _ => j) (by legal) (z.base.sup u v)
    (z.a.cut U ⊔ z.a.cut V), z.a.join_defect U V]

/-! ## Comparison -/

theorem det_le_d (U) : z.det U ≤ z.a.d U := by
  unfold det
  apply sub_le_self
  apply mul_nonneg z.M_pos.le
  focus_sum; intro i
  exact mul_nonneg (Good.r_cost i).1 (B.leak_nn ..)

@[simp] theorem det_bot : z.det ⊥ = 0 := by
  simp [det, leak, avg]


private theorem ref_fee {U} (u : z.a.Cheap U) (low : z.a.d U ≺ₐ[z.b] z.p) (i : z.I) :
    avg (fun j => z.T * z.a.pen (z.edge i j) (z.refCut i) U)
    =ₐ[z.b] z.r i * B.leak U (z.refCut i) := by
  have sz := z.J_mod
  let V := z.refCut i
  let d := fun j => z.r i / z.T * B.leak U V - z.a.pen (z.edge i j) V U
  have ld : Legal d := by unfold d; legal
  have up : Scale.sum d ≤ₐ[B.r]
      z.a.d (U ⊓ V) + z.a.d (U ⊔ V) - (z.a.d U + z.a.d V) :=
    Batch.discounts sz (Good.batch_sheets i) z.base _ (Good.drop i) (z.cheap_ref i) u
  have low' : z.a.d V ≺ₐ[z.b] z.p := Good.ref_cost i
  have lo : 0 ≤ₐ[B.r] Scale.sum d := by
    focus_sum
    intro j
    unfold d
    trop only [(Good.drop i j).discount (show z.a.Cheap V from z.cheap_ref i) u]
  have tiny : Scale.sum d ≺ₐ[z.b] z.p := by
    trop only [lo, up, low, low', Good.d_upper (z:=z) (U ⊓ V), Good.d_upper (z:=z) (U ⊔ V)]
  rw [sum_avg d] at tiny
  have tiny' : z.T * avg d ≺ₐ[z.b] 1 := by
    have wEq : z.w = G.res (hcard z.J) / 2 := rfl
    trop only [tiny,z.p_mul_T,wEq]

  have e : z.T * avg d = z.r i * B.leak U (z.refCut i) -
      avg (fun j => z.T * z.a.pen (z.edge i j) (z.refCut i) U) := by
    focus_sum
    intro j
    cash only
  trop only [e,tiny']

private theorem replace_fee (i : z.I) (j : z.J) (U : X.Sub) :
    z.T * z.fee i j U =ₐ[z.b]
    z.T * z.a.pen (z.edge i j) (z.refCut i) U := by
  have tiny : z.T * (z.fee i j U - z.a.pen (z.edge i j) (z.refCut i) U) ≺ₐ[z.b] 1 := by
    unfold fee
    trop only [(Good.drop i j).lip_opp U (Good.opp_cheap i) (z.cheap_ref i),
      (Good.drop i j).lip_opp U (z.cheap_ref i) (Good.opp_cheap i), Good.opp_close i]
  rwa [mul_sub] at tiny

theorem bid_det {U} (low : z.a.d U ≺ₐ[z.b] z.p) : z.bid U =ₐ[z.b] z.det U := by
  have e : z.bid U =
      z.a.d U - z.M * avg (fun i => avg (fun j => z.T * z.fee i j U)) := by
    rw [← z.mass' (fun i => avg fun j => z.T * z.fee i j U), bid]
    congr 1
    focus_sum; intro i
    focus_sum; intro j
    cash only
  rw [e, det]
  focus_sum
  intro i
  have h : avg (fun j => z.T * z.fee i j U)
      =ₐ[z.b] z.r i * B.leak U (z.refCut i) := by
    apply AlmostEq.trans _ (z.ref_fee (by trop) low i)
    focus_sum
    exact fun j => z.replace_fee i j U
  trop +ring only [h, z.M * (avg (fun j => z.T * z.fee i j U)
    - z.r i * B.leak U (z.refCut i))]

end Mill
end OAI.NumberTheory.RankCircuits.MW
