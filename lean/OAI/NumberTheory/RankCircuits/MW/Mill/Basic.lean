/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Batch
public import OAI.NumberTheory.RankCircuits.MW.Average
public import OAI.NumberTheory.RankCircuits.HX.Hyper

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

def Book.kol (B : Book C) (U V : X.Sub) : G.R := 1 - B.len (U ⊔ V)

@[legal] theorem Book.legal_kol : Legal (fun (U V : X.Sub) => B.kol U V) := by
  unfold kol; legal

/-- Data for a sweep. -/
structure Mill (B : Book C) (X : C.Obj) where
  /-- records -/
  I : NSA.Obj.{0}
  [smallI : G.Small I]
  [neI : Nonempty I]
  /-- sheets -/
  J : NSA.Obj.{0}
  [smallJ : G.Small J]
  [neJ : Nonempty J]
  [testSample : Testable (I ⟶ᵢ J)]
  /-- source -/
  V : C.Obj
  s : B.Label V
  /-- base label -/
  a : B.Label X
  /-- number of records representing mass 1 -/
  T : G.R
  /-- output precision -/
  b : G.R

  /-- expanded label per record -/
  label : I → B.Label X
  /-- core evaluations -/
  f : J → (V ⟶ₕ X)
  /-- record evaluations -/
  g : I → J → (V ⟶ₕ X)
  /-- record cuts -/
  A : I → X.Sub
  /-- reference cuts in core -/
  refCut : I → X.Sub
  /-- opponent cuts in core -/
  opp : I → X.Sub
  /-- charges -/
  r : I → G.R
  /-- interaction charges -/
  pair : I → I → G.R
  /-- incoming edges for core, by sheet difference -/
  edge : I → J → B.Label X
  /-- taking sheet difference -/
  turn : J → J → J
  legal_label : Legal label
  legal_f : Legal f
  legal_g : Legal g
  legal_A : Legal A
  legal_refCut : Legal refCut
  legal_opp : Legal opp
  legal_r : Legal r
  legal_pair : Legal pair
  legal_edge : Legal edge
  legal_turn : Legal turn

namespace Mill

attribute [instance] smallI smallJ neI neJ testSample
attribute [legal] legal_label legal_f legal_g legal_A legal_refCut legal_opp
  legal_r legal_pair legal_edge legal_turn

variable (z : Mill B X)

instance : HFinite z.I := G.small_hFinite _
instance : HFinite z.J := G.small_hFinite _

/-- Samples -/
abbrev Ω := z.I ⟶ᵢ z.J

def n : G.R := G.res (hcard z.I)
def w : G.R := G.res (hcard z.J) / 2
def p : G.R := z.w / z.T
def M : G.R := z.n / z.T

/-- Core restriction at a single cut. -/
def focus (U : X.Sub) : z.V.Sub := ⋀ₕ j, (z.f j).preimage U

@[legal] theorem legal_focus : Legal z.focus := by unfold focus; legal


open scoped Classical in
/-- Charged interaction, earlier records only. -/
def pastCharge (i k : z.I) : G.R :=
  if k ∈ past i then z.pair i k else 0

@[legal] theorem legal_pastCharge : Legal z.pastCharge := by unfold pastCharge; legal

/-- The record-to-record ticket hypothesis for evaluation at `i`, sample `α`. -/
def Fence (i : z.I) (α : z.Ω) : Prop :=
  ∃ (e : z.I → B.Label X) (V : z.I → X.Sub),
    Legal e ∧ Legal V ∧ (z.label i).Batch e ∧
    ∀ k, (z.label i).Drop (e k) (z.pastCharge i k / z.T) ∧
      (z.label i).Cheap (V k) ∧
      (k ∈ past i →
        B.kol (V k) (z.A i) =ₐ[z.b] B.kol (z.refCut k) (z.refCut i)) ∧
      ∀ D : z.V.Sub,
        (k ∈ past i → (z.g k (α k)).image D ≤ z.A k) →
        z.s.send D (z.g i (α i)) ≤ (z.label i).cut (V k) ⊔ (e k).cut ⊤

class Good : Prop where
  b_mod : z.b ≼ₐ[B.r] 1
  T_size : 0 < z.T ∧ 1 ≺ₐ[z.b] z.T ∧ z.T ≼ₐ[B.r] 1
  p_large : 1 ≺ₐ[z.b] z.p
  p_mod : z.p ≼ₐ[B.r] 1
  M_mod : z.M ≼ₐ[z.b] 1
  len : B.len (⊤ : X.Sub) = 1
  width : B.len (⊤ : z.V.Sub) = z.w
  d_upper (U) : z.a.d U ≤ₐ[B.r] 0
  d_top : z.a.d ⊤ =ₐ[B.r] 0
  s_top : z.s.d ⊤ =ₐ[B.r] 0
  core (j) : z.s.Arrow z.a (z.f j)
  separate : z.focus ⊥ = ⊥
  record (i j) : z.s.Arrow (z.label i) (z.g i j)
  expand (i) : (z.label i).Drop z.a (z.p * z.r i)
  r_cost (i) : 0 ≤ z.r i ∧ z.r i ≼ₐ[z.b] 1
  pair_cost (i k) : 0 ≤ z.pair i k ∧ z.pair i k ≼ₐ[z.b] 1
  pair_symm (i k) : z.pair i k = z.pair k i
  pair_self (i) : z.pair i i = 0
  A_cost (i) : z.a.d (z.A i) ≺ₐ[z.b] z.p
  ref_cost (i) : z.a.d (z.refCut i) ≺ₐ[z.b] z.p
  opp_cheap (i) : z.a.Cheap (z.opp i)
  opp_len (i) : B.len (z.opp i) = B.len (z.A i)
  opp_close (i) : B.leak (z.opp i) (z.refCut i) ≺ₐ[z.b] 1 ∧
    B.leak (z.refCut i) (z.opp i) ≺ₐ[z.b] 1
  fence (i α) : z.Fence i α
  turn_perm (j) : Function.Bijective (z.turn j)
  drop (i j) : z.a.Drop (z.edge i j) (z.r i / z.T)
  batch_sheets (i) : z.a.Batch (z.edge i)

  batch_records (k : z.I → z.J) : Legal k → z.a.Batch (fun i => z.edge i (k i))
  test (i j k D) : (z.g i k).image D ≤ z.A i →
    z.s.send D (z.f j) ≤ z.a.cut (z.opp i) ⊔ (z.edge i (z.turn j k)).cut ⊤
  probe (i U D) : z.a.Cheap U → D ≤ z.focus U →
    B.leak U (z.refCut i) - B.len U + B.len D / z.w ≤ₐ[z.b]
      avg (fun j => B.leak D ((z.g i j).preimage (z.A i)))

namespace Bounds

attribute [scoped trop_trigger b] Good.b_mod
attribute [scoped trop_trigger T] Good.T_size
attribute [scoped trop_trigger p] Good.p_large Good.p_mod
attribute [scoped trop_trigger M] Good.M_mod
attribute [scoped trop_trigger r] Good.r_cost
attribute [scoped trop_trigger pair] Good.pair_cost

end Bounds

open scoped Bounds

theorem n_pos : 0 < z.n := G.small_card_pos _
theorem w_pos : 0 < z.w := half_pos (G.small_card_pos _)

variable [z.Good]

theorem T_pos : 0 < z.T := Good.T_size.1
theorem p_pos : 0 < z.p := div_pos z.w_pos z.T_pos
theorem M_pos : 0 < z.M := div_pos z.n_pos z.T_pos
theorem p_mul_T : z.p * z.T = z.w := div_mul_cancel₀ _ z.T_pos.ne'
theorem M_mul_T : z.M * z.T = z.n := div_mul_cancel₀ _ z.T_pos.ne'

namespace Bounds
attribute [scoped cash_rule rhs] n_pos w_pos T_pos p_pos M_pos
attribute [scoped trop_trigger p] p_pos
attribute [scoped trop_trigger M] M_pos
attribute [scoped trop_trigger w] w_pos
attribute [scoped trop_trigger n] n_pos
end Bounds

theorem n_mod : z.n ≼ₐ[B.r] 1 := by trop [z.M_mul_T]
theorem w_mod : z.w ≼ₐ[B.r] 1 := by trop [z.p_mul_T]

theorem I_mod : G.res (hcard z.I) ≼ₐ[B.r] 1 := z.n_mod
theorem J_mod : G.res (hcard z.J) ≼ₐ[B.r] 1 := by
  have h := z.w_mod; unfold w at h; trop only [h]

theorem n_w : z.n / z.w = z.M / z.p := by cash unfold [M,p]

namespace Bounds
attribute [scoped trop_trigger n] n_mod
attribute [scoped trop_trigger w] w_mod
end Bounds

theorem base : z.a.Solid where
  len := by trop [Good.len z]
  upper U := by trop [Good.d_upper (z:=z) U]
  top := by trop [Good.d_top (z:=z)]

theorem cheap_A (i) : z.a.Cheap (z.A i) := by trop [Good.A_cost i]
theorem cheap_ref (i) : z.a.Cheap (z.refCut i) := by trop [Good.ref_cost i]
theorem label_A (i) : (z.label i).Cheap (z.A i) :=
  (Good.expand i).cheap_iff.mpr (z.cheap_A i)

include z
theorem len_bounds (U : X.Sub) : 0 ≤ B.len U ∧ B.len U ≤ 1 :=
  ⟨B.len_nn U, (B.len_mono le_top).trans_eq (Good.len z)⟩

theorem leak_bounds (U V : X.Sub) : 0 ≤ B.leak U V ∧ B.leak U V ≤ 1 := by
  constructor <;> cash [B.leak_nn U V,B.leak_inf U V,z.len_bounds U,B.len_nn (U ⊓ V)]

theorem kol_bounds (U V : X.Sub) : 0 ≤ B.kol U V ∧ B.kol U V ≤ 1 := by
  constructor <;> cash [z.len_bounds (U ⊔ V)] unfold [kol]

theorem len_A (i) : B.len (z.A i) =ₐ[z.b] B.len (z.refCut i) := by
  have h := Good.opp_close i
  rw [leak_inf, leak_inf, inf_comm (z.refCut i)] at h
  trop only [h,Good.opp_len i]


omit [z.Good]
theorem mass (f : z.I → G.R) (hf : Legal f := by legal) :
    Scale.sum f / z.T = z.M * avg f := by
  rw [sum_avg f]
  cash unfold [M,n]

theorem mass' (f : z.I → G.R) (hf : Legal f := by legal) :
    Scale.sum (fun i => f i / z.T) = z.M * avg f := by
  rw [← z.mass f]
  focus_sum
  intro; rfl

end Mill
end OAI.NumberTheory.RankCircuits.MW
