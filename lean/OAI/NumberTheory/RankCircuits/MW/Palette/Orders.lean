/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Shop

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

variable (B : Basin R)

/-- Energy price. -/
def Energy (P : Palette R ι) (s : ℝ) (L : Pole ι) {B : Basin R} (X : B.Pt) (J : ℝ) :=
  ∃ t, Blue t ∧ HasSt (R.energy (P.loop L) t X.flag) (s*J)

structure Order where
  I : Type
  [fin : Fintype I]
  /-- Energy scalar -/
  s : ℝ
  L : Pole ι
  W : Mark ι
  w : I → ℝ
  z : I → ι → ℝ
  m : ℝ
  F : I → B.Pt
  h : I → ℝ
  valid : Permits C W
  scale : B.rate = P.ρ * s
  positive : 0 < m
  nn (i) : 0 ≤ w i
  mirror : ∃ j : Equiv.Perm I, (∀ i, w (j i) = w i) ∧ (∀ i, z (j i) = -z i)
  mass_pos : 0 < ∑ i, w i
  total_pos : 0 < ∑ i, w i * mass (z i)
  offers (i) : Bid (pigment C.E) P.Reg P.spot W L (z i) (F i) (h i)

namespace Order
attribute [instance] fin
variable {P B} (O : P.Order B)

def A := ∑ i, O.w i
def D := ∑ i, O.w i * mass (O.z i)

def mix (i) := O.w i * (O.A * mass (O.z i) + O.D)
def pair (i j) := O.w i * O.w j * mass (O.z i - O.z j)

def Radius (X : B.Pt) := ∑ i, O.mix i * dist X (O.F i)^2 / 2
def Paired := ∑ i, ∑ j, O.pair i j * dist (O.F i) (O.F j)^2 / 4

def Wins (X : B.Pt) (H J : ℝ) :=
  O.m * (O.A*H + O.D*J) + O.Radius X - O.Paired ≤ O.m * ∑ i, O.w i * O.h i

/-- Weight multiple and global inequality multiple. -/
def k := O.s / O.m
def M := O.k ^ 2 * P.ρ

theorem pos : 0 < P.ρ ∧ 0 < O.s ∧ 0 < O.k ∧ 0 < O.M := by
  have p : 0 < P.ρ * O.s := O.scale ▸ B.pos
  obtain ⟨x,y⟩ := (mul_pos_iff.mp p).resolve_right (fun t => P.nonneg.not_gt t.1)
  have z : 0 < O.k := div_pos y O.positive
  exact ⟨x,y,z,mul_pos (sq_pos_of_pos z) x⟩

theorem factor : O.k * B.rate = O.M * O.m := by
  rw [O.scale,M]; unfold k; field_simp [O.positive.ne']

theorem valid_z (i) : Allowed C (O.z i) := (O.offers i).1

/-- Raw entries. -/
def pen (i) := P.ink (O.z i)
def v (i) := (up (O.k * O.w i) : C.G.R)
def r (i) := R.charge (O.pen i)
def t (i j) := R.charge (O.pen i - O.pen j)
def a := ∑ i, O.v i
def d := ∑ i, O.v i * O.r i
def mix' (i) := O.v i * (O.a * O.r i + O.d)
def pair' (i j) := O.v i * O.v j * O.t i j

theorem pen_mark (i) : R.Mark (O.pen i) := P.ink_mark (O.valid_z i)
theorem v_nn (i) : 0 ≤ O.v i := up_nn (mul_nonneg O.pos.2.2.1.le (O.nn i))

theorem sum_st {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
    {I : Type} [Fintype I] {f : I → K} {g : I → ℝ} (p : ∀ i, HasSt (f i) (g i)) :
    HasSt (∑ i, f i) (∑ i, g i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using (HasSt.zero (K:=K))
  | @insert i s b h => rw [Finset.sum_insert b, Finset.sum_insert b]; exact (p i).add h

theorem v_st (i) : HasSt (O.v i) (O.k * O.w i) := HasSt.of_up _
theorem r_st (i) : HasSt (O.r i) (P.ρ * mass (O.z i)) := P.charge (O.valid_z i)
theorem t_st (i j) : HasSt (O.t i j) (P.ρ * mass (O.z i - O.z j)) := by
  unfold t pen; rw [← map_sub]
  refine P.charge (fun l => ?_)
  rw [Pi.sub_apply,mul_sub]
  exact (pigment C.E).sub_mem (O.valid_z i l) (O.valid_z j l)

theorem a_st : HasSt O.a (O.k * O.A) := by
  rw [A,Finset.mul_sum]; exact sum_st O.v_st
theorem d_st : HasSt O.d (O.k * P.ρ * O.D) := by
  rw [D,Finset.mul_sum]; apply sum_st; intro i
  convert (O.v_st i).mul (O.r_st i) using 1; ring

theorem mix_st (i) : HasSt (O.mix' i) (O.M * O.mix i) := by
  convert (O.v_st i).mul ((O.a_st.mul (O.r_st i)).add O.d_st) using 1
  · rfl
  unfold M mix; ring

theorem pair_st (i j) : HasSt (O.pair' i j) (O.M * O.pair i j) := by
  convert ((O.v_st i).mul (O.v_st j)).mul (O.t_st i j) using 1
  · rfl
  unfold M pair; ring

theorem st_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
    {x : K} {a : ℝ} (h : HasSt x a) (p : 0 < a) : 0 < x ∧ 1 ≼ x := by
  trop -triggers only [((HasSt.zero (K:=K)).lt h).mp p]

theorem a_pos : 0 < O.a ∧ 1 ≼ O.a := st_pos O.a_st (mul_pos O.pos.2.2.1 O.mass_pos)
theorem d_pos : 0 < O.d ∧ 1 ≼ O.d :=
  st_pos O.d_st (mul_pos (mul_pos O.pos.2.2.1 O.pos.1) O.total_pos)

theorem mix_nn (i) : 0 ≤ O.mix' i :=
  mul_nonneg (O.v_nn i) (add_nonneg (mul_nonneg O.a_pos.1.le (O.pen_mark i).le.1) O.d_pos.1.le)

theorem heavy : ∃ i, 0 < O.mix' i ∧ 1 ≼ O.mix' i := by
  obtain ⟨i,p⟩ : ∃ i, 0 < O.w i := by
    by_contra! h; exact O.mass_pos.not_ge (Finset.sum_nonpos (fun i _ => h i))
  exact ⟨i,st_pos (O.mix_st i) (mul_pos O.pos.2.2.2 <| mul_pos p <|
    add_pos_of_nonneg_of_pos (mul_nonneg O.mass_pos.le (mass_nonneg _)) O.total_pos)⟩

private theorem para {z w} (x : R.Mark z) (y : R.Mark w) :
    R.charge (z+w) + R.charge (z-w) = 2*(R.charge z + R.charge w) := by
  have l : R.q (z+w) + R.q (z-w) = 2*(R.q z + R.q w) := by
    have k : tint C.E (z+w) + tint C.E (z-w) = 2*(tint C.E z + tint C.E w) := by
      standardize
      rw [map_add,map_sub]; norm_num; exact C.E.height_quad ..
    unfold Rotor.q
    rw [←add_div,←add_div,←mul_add,←mul_add,k]
    ring
  rw [(x.add y).eq,(x.sub y).eq,x.eq,y.eq]
  rtrop only [l,(x.add y).small,(x.sub y).small,x.small,y.small,R.below]

theorem center (i) : ∑ j, O.v j * O.t i j = O.a * O.r i + O.d := by
  obtain ⟨e,l,n⟩ := O.mirror
  let f j := O.v j * O.t i j
  have h : (∑ j, f (e j)) + (∑ j, f j) = 2*((∑ j, O.v j) * O.r i + O.d) := by
    unfold d; focus_sum; intro j
    have p : O.pen (e j) = - O.pen j := by simp [pen,n]
    have q : O.v (e j) = O.v j := by rw [v,l,v]
    simp only [f,t,r,q,p,sub_neg_eq_add]
    rw [←mul_add,para (O.pen_mark i) (O.pen_mark j)]
    ring
  rw [Equiv.sum_comp e f] at h
  change (∑ j, f j) = (∑ j, O.v j) * O.r i + O.d
  cash only [h]

theorem table : R.Table O.pen O.v O.r O.t O.a O.d where
  weight i := ⟨O.v_nn i, by trop -triggers only [(O.v_st i).bdd]⟩
  single _ := .refl _
  pair _ _ := .refl _
  mass := .refl _
  bid := .refl _
  unit := by trop -triggers only [O.d_pos]
  center i := by rw [O.center]; exact .refl _

theorem row (i) : ∑ j, O.pair i j = O.mix i := by
  have e : ∑ j, O.pair' i j = O.mix' i := by
    simp only [pair',mul_assoc,← Finset.mul_sum,O.center]; rfl
  have h := sum_st (O.pair_st i)
  rw [e,← Finset.mul_sum] at h
  exact mul_left_cancel₀ O.pos.2.2.2.ne' (h.unique (O.mix_st i))

theorem pair_comm (i j) : O.pair i j = O.pair j i := by
  have p : mass (O.z i - O.z j) = mass (O.z j - O.z i) := by
    unfold mass; focus_sum; intro l; simp only [Pi.sub_apply]; ring
  unfold pair; rw [p]; ring
