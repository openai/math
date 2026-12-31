module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Combine
import OAI.NumberTheory.Langlands.PagesOverlap

/-! No unused slot. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record

open Geometry.Langlands LinearAlgebra.Langlands
open Panel _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

def page (i) : Page (A.Box (R.n i)) (A.I × Bool) where
  Letter j := (A.s j.2).Tape (R.n i)
  enc :=
    { toFun := fun x j => x () j.1 j.2
      invFun := fun y _ j q => y (j,q)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {q : Bool} {j : A.I}

lemma unused_x (h : j ∉ Set.range (A.seat q)) (i o g a) :
    (R.page i).read {(j,q)} ≤ R.xRead o g i a := by
  have hp : PrimitiveVec ((R.tile o i).top ∘ R.xvec g i a) :=
    (A.primitive_col ..).map _
  rw [xRead, Tile.erase_eq _ _ hp]
  let M := (R.tile o i).expose Unit hp
  have h0 (t) : M.plug t () j q = 0 := by
    change _ * R.xvec g i a j q = 0
    rw [xvec, ArrayPair.col, A.fill_miss _ h, mul_zero]
  intro x y hx
  apply (R.page i).same_part.mpr
  intro _ he
  rcases he with rfl
  have e := congrArg (fun z : A.Box _ => z () j q) ((M.erase_same x y).mp hx)
  simp only [Pi.sub_apply, h0, sub_zero] at e
  exact e

lemma unused_y (h : j ∉ Set.range (A.seat q)) (i o g a) :
    R.yRead o g i a ≤ (R.page i).read ({(j,q)}ᶜ) := by
  intro x y hx
  have hp : PrimitiveVec ((R.tile o i).tail ∘ R.yvec g i a) :=
    (A.primitive_row ..).map _
  rw [yRead, Tile.peek_part _ _ hp]
  apply funext
  intro u
  apply congrArg (R.tile o i).suf
  funext p
  rw [yvec, ArrayPair.row, A.dot_fill, A.dot_fill]
  congr 1
  funext k
  apply ((R.page i).same_part.mp hx) (A.seat p k,p)
  intro e
  change (_,_) = (_,_) at e
  cases e
  exact h ⟨_,rfl⟩

private lemma orth_neg {Ω X : Type} [Finite Ω] [Nonempty Ω]
    [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)
    {x y : Reading Ω} (h : x ≤ y) :
    pairing (B y.negPoint) (B x.point) = 0 := by
  rw [B.pairing_negPoint, pairing_comm, B.pairing_of_le h, sub_self]

private lemma opp_neg {Ω X : Type} [Finite Ω]
    [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)
    {ι : Type} [Fintype ι] (p : Page Ω ι) (s : Set ι) :
    ConeOpposite (B (p.read s).point) (B (p.read sᶜ).negPoint) := by
  classical
  have e : s.indicator (1 : ι → ℝ) + (sᶜ.indicator 1 - 1) = 0 := by
    ext i
    by_cases h : i ∈ s <;> simp [Set.indicator, h]
  rw [ConeOpposite, ← Page.point_indicator, ← Page.point_indicator_sub_one,
    ← Book.map_point_add, e]
  simp

variable [Session.API] [Session.FrameAPI] [Session.Moves] [TileAPI] [BookAPI]

lemma Live.fits {R : Record A} (h : R.Live) : A.Fits := by
  intro q j
  by_contra hmiss
  let b := false
  let s : Set (A.I × Bool) := {(j,q)}
  let r i := (R.page i).read s
  let r' i := (R.page i).read sᶜ
  let z := R.put b fun i => (r i).point
  let w := R.put b fun i => (r' i).negPoint
  have hz : R.S.Mild z := (R.reg b).mild_point
  have hw : R.S.Mild w := (R.reg b).mild_negPoint
  have hop := R.S.book_opp hz hw (.of_forall fun i Q =>
    opp_neg (((R.S.P i).book Q).onFactor ((R.reg b).e i)) (R.page i) s)
  have he : pairing (R.S.book z) (R.S.book z) = 1 := by
    have hm i : (r i).part.mass = Real.log (Nat.card ((A.s q).Tape (R.n i))) := by
      classical
      rw [show (r i).part = (R.page i).part s from rfl, Page.mass_part_indicator]
      simp [Set.indicator, s, Page.weight, page]
    have he := (R.reg b).energy_point (x := r)
      ((R.cap q).congr fun i => by rw [hm, R.rate])
    exact he.trans (by rw [mass, one_mul])
  have hu : 0 ≤ pairing (R.base b) (R.S.book z) := by
    apply frameSum_nonneg
    intro k
    let t := A.xkey A.longest k
    change 0 ≤ pairing (R.x _ b t) _
    rw [← R.S.spec.eval_book (R.clean_low t) hz]
    refine R.S.eval_pair_nonneg (R.clean_low t) (R.calm_x ..) hz.calm tendsto_const_nhds
      (.of_forall fun i a Q => ?_)
    rw [mul_zero, neg_zero]
    exact (orth_neg (((R.S.P i).book Q).onFactor ((R.reg b).e i))
      (R.unused_x hmiss i (front false) t a)).ge
  have hu' : 0 ≤ pairing (R.peak b) (R.S.book w) := by
    obtain ⟨v,m,hv,hm⟩ := h
    rw [← R.loud_eq hv hm (back false) A.longest 1]
    apply frameSum_nonneg
    intro k
    let t := A.ykey A.longest 1 k
    change 0 ≤ pairing (R.y _ b _ t) _
    rw [← R.S.spec.eval_book (R.clean_high v m t) hw]
    refine R.S.eval_pair_nonneg (R.clean_high ..) (R.calm_y ..) hw.calm tendsto_const_nhds
      (.of_forall fun i a Q => ?_)
    rw [mul_zero, neg_zero, pairing_comm]
    exact (orth_neg (((R.S.P i).book Q).onFactor ((R.reg b).e i))
      (R.unused_y hmiss i (back false) t a)).ge
  have h0 := pad (h.recovery b) hop hu hu'
  have hx : pairing (R.S.book z) (R.reg b).full = 1 := ((R.reg b).ends r).pair_LF.trans he
  rw [pairing_comm, hx] at h0
  exact not_le_of_gt zero_lt_one h0

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
