/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Orders

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin Assembly
open scoped Tally

namespace Order
variable {B : Basin R} {P} (O : P.Order B)

def bank := O.m * ∑ i, O.w i * O.h i

theorem bank_cap (f : O.I → C.G.R)
    (h : ∀ i, Capped (f i) (B.rate*O.h i)) :
    Capped (∑ i, O.v i * f i) (O.M * O.bank) := by
  rw [bank,←mul_assoc,←O.factor,Finset.mul_sum]
  apply Capped.sum; intro i _
  rw [mul_mul_mul_comm]
  exact (h i).mul (O.v_st i) (O.v_nn i)

def Pairs (F : O.I → B.Pt) :=
  ∑ i, ∑ j, O.pair' i j * sqDist (F i).flag (F j).flag / 4

def Mix (F : O.I → B.Pt) (Z : S.V.Flag) :=
  ∑ i, O.mix' i * sqDist Z (F i).flag / 2

def Actual (F : O.I → B.Pt) (Z : S.V.Flag) (e : Test C.E) :=
  O.a * S.height (carry S (P.gate O.W) Z) + O.d * R.energy (P.loop O.L) e Z +
      O.Mix F Z - O.Pairs F

variable {O} {F : O.I → B.Pt} {Z : S.V.Flag} {e : Test C.E}

private theorem diag (h : ∀ i, dist (O.F i) (F i) = 0) (i X) :
    dist X (O.F i) = dist X (F i) := by
  cash only [dist_triangle X (O.F i) (F i),dist_triangle X (F i) (O.F i),h i,
    dist_comm (O.F i) (F i)]

theorem pairs (h : ∀ i, dist (O.F i) (F i) = 0) : HasSt (O.Pairs F) (O.M * O.Paired) := by
  rw [Paired,Finset.mul_sum]
  apply sum_st; intro i; rw [Finset.mul_sum]; apply sum_st; intro j
  rw [diag h,dist_comm (O.F i),diag h,dist_comm (F j),
    ←mul_div_assoc,← mul_assoc]
  exact ((O.pair_st i j).mul ((F i).sd (F j))).div (.ofNat 4) (by norm_num)

theorem mix_total (h : ∀ i, dist (O.F i) (F i) = 0) (X) :
    HasSt (O.Mix F X.flag) (O.M * O.Radius X) := by
  rw [Radius,Finset.mul_sum]; apply sum_st; intro i
  rw [diag h,←mul_div_assoc,←mul_assoc]
  exact ((O.mix_st i).mul (X.sd (F i))).div (.ofNat 2) (by norm_num)

theorem bounded (h : ∀ i, dist (O.F i) (F i) = 0)
    (a : Capped (O.Actual F Z e) (O.M * O.bank)) :
    S.height (carry S (P.gate O.W) Z) ≼ 1 ∧ R.energy (P.loop O.L) e Z ≼ 1 ∧
      Z.nd B.origin ≼ 1 := by
  obtain ⟨i,p⟩ := O.heavy
  have d : O.mix' i * (Z.nd (F i).flag)^2 / 2 ≤ O.Mix F Z := by
    rw [← S.sd,Mix]
    apply Finset.single_le_sum (a:=i) _ (Finset.mem_univ i)
    intro j _
    rw [S.sd]; exact div_nonneg (mul_nonneg (O.mix_nn j) (sq_nonneg _)) (by norm_num)
  apply And.imp_right (And.imp_right (F i).mem)
  unfold Actual at a
  trop only [a,p,d,(pairs h).bdd,S.height_nn (carry S (P.gate O.W) Z),
    R.energy_nn (P.loop O.L) e Z,O.a_pos,O.d_pos]

theorem finish {X : B.Pt} {H J : ℝ} (h : ∀ i, dist (O.F i) (F i) = 0)
    (a : Capped (O.Actual F X.flag e) (O.M * O.bank))
    (l : HasSt (S.height (carry S (P.gate O.W) X.flag)) (B.rate*H))
    (k : HasSt (R.energy (P.loop O.L) e X.flag) (O.s*J)) :
    O.Wins X H J := by
  have st := (((O.a_st.mul l).add (O.d_st.mul k)).add (mix_total h X)).sub (pairs h)
  unfold Wins
  apply (mul_le_mul_iff_right₀ O.pos.2.2.2).mp
  rw [mul_sub,mul_add,←mul_assoc,←O.factor]
  refine le_trans (le_of_eq ?_) (a.back st)
  rw [O.scale]; ring

variable (O)

theorem fill (bg : R.BG) :
    ∃ X : B.Pt, ∃ H J, P.spot O.W X H ∧ P.Energy O.s O.L X J ∧ O.Wins X H J := by
  choose F h Z z p using fun i => place (L:=O.L) O.valid (O.valid_z i) (O.offers i).2.1 (O.offers i).2.2
  obtain ⟨x,t,q⟩ := bg (P.loop O.L) (P.works O.valid) B.cap O.table z
  have a : Capped (O.Actual F x t) (O.M * O.bank) :=
    (O.bank_cap _ p).down (through q.main)
  obtain ⟨b,d,m⟩ := bounded h a
  obtain ⟨H,l⟩ := B.sell b
  obtain ⟨J,k⟩ : ∃ J, HasSt (R.energy (P.loop O.L) t x) (O.s*J) :=
    ⟨_/O.s,by rw [mul_div_cancel₀ _ O.pos.2.1.ne']; exact has_sts d⟩
  exact ⟨⟨x,q.box,m⟩,H,J,Paid.price (.st l),⟨t,q.blue,k⟩,finish h a l k⟩
