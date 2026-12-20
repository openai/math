/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Root
public import OAI.NumberTheory.RankCircuits.MW.Kite.Quad
public import OAI.NumberTheory.RankCircuits.MW.Mill.Bill

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Mill
open scoped Bounds
variable {B : Book C} {z : Mill B V}
variable {k : Kite G} {F : k.I → V.Flag}
set_option linter.unusedSectionVars false


structure Code (z : Mill B V) (k : Kite G) (F : k.I → V.Flag) where
  addr : z.I → k.I
  legal_addr : Legal addr
  legal_flags : Legal F
  good : k.Good z.b
  r (i) : z.r i = k.r (addr i)
  pair (i j) : z.pair i j = k.t (addr i) (addr j)
  moment (q : k.I → G.R) (lq : Legal q) (mq : ∀ i, q i ≼ₐ[z.b] 1) (U) :
    z.M * avg (fun i => q (addr i) * B.leak U (z.refCut i)) =ₐ[z.b]
      -Scale.sum (fun i => k.w i * q i * mom (F i) U)

structure PaysFor (z : Mill B V) (H E : Levy V) (bank : G.R) : Prop where
  fee : -(z.M * avg (fun i => z.a.d (z.A i))) ≤ₐ[z.b] bank
  height (U) : z.a.d U =ₐ[z.b] -H.rate U
  energy (U) : z.a.Cheap U → E.rate U ≤ₐ[z.b] z.energy U

variable [z.Good]

variable (z) in
include z in
theorem defect_eq (U : V.Sub) :
    Quad.defect U = 1 - B.len U := by
  have h : V.dim / B.unit = 1 := Good.len z
  cash only [h, B.unit_pos] unfold [Quad.defect,Book.len]

namespace Code
attribute [legal] legal_addr
variable (c : z.Code k F)
include c

theorem det (U) :
    z.det U =ₐ[z.b] z.a.d U + Scale.sum (fun i => k.w i * k.r i * mom (F i) U) := by
  simp only [Mill.det,c.r]
  trop only [c.moment _ k.legal_r (fun i => (c.good.r i).2) U]

theorem kol (q : k.I → G.R) (lq : Legal q) (mq : ∀ i, q i ≼ₐ[z.b] 1) (U) :
    z.M * avg (fun i => q (c.addr i) * B.kol U (z.refCut i)) =ₐ[z.b]
      Scale.sum (fun i => k.w i * q i * (mom (F i) U - mom (F i) ⊤)) := by
  have eq (V') : B.kol U V' = B.leak ⊤ V' - B.leak U V' := by
    rw [Book.kol, Book.leak_sup, Book.leak_sup, top_sup_eq, Good.len z]
    cash
  have : Legal F := c.legal_flags
  simp only [eq]
  tally_trop +ring only [c.moment q lq mq U, c.moment q lq mq ⊤]

theorem pair_flag (q : k.I → G.R) (lq : Legal q) (mq : ∀ i, q i ≼ₐ[z.b] 1)
    {a} (p : a ≤ 0) (m : a ≼ₐ[z.b.val] 1) {X} (hx : X.Within a 0) :
    z.M * avg (fun i => q (c.addr i) * (mom X (z.refCut i) - mom X ⊤)) =ₐ[z.b]
      Scale.sum (fun i => k.w i * q i * dot X (F i)) := by
  have : Legal F := c.legal_flags
  have ma : G.Mod a := by rtrop only [m]
  simp_rw [Quad.tail a ma hx p, dot_lift, fun i => lift_neg_window hx p (mom (F i))]
  unfold avg; layer t
  split
  · simp only [z.defect_eq,sup_comm _ (X.cut t)]
    exact Or.inr ⟨c.kol q lq mq _,by rtrop⟩
  · left
    tally_cash

variable {H E : Levy V} {bank : G.R}

/-- The sample interaction is (through b) exactly that of the flag charges. -/
theorem interaction {a} (p : a ≤ 0) (m : a ≼ₐ[z.b.val] 1)
    (hf : ∀ i, (F i).Within a 0) :
    z.M^2 / 2 * avg (fun i => avg (fun j => z.pair i j * B.kol (z.refCut i) (z.refCut j))) =ₐ[z.b]
      k.interaction (fun i j => dot (F i) (F j)) := by
  simp only [c.pair]
  have : Legal F := c.legal_flags
  have := c.good.count
  calc
    _ =ₐ[z.b] z.M / 2 * avg (fun i => Scale.sum fun j =>
        k.w j * k.t (c.addr i) j * (mom (F j) (z.refCut i) - mom (F j) ⊤)) := by
      focus_sum; intro i
      have e := (c.kol (k.t (c.addr i)) (by legal) (fun _ => (c.good.t ..).2)
        (z.refCut i)).mul_left (show z.M/2 ≼ₐ[z.b] 1 by trop)
      trop +ring only [e]
    _ =ₐ[z.b] _ := by
      unfold Kite.interaction
      focus_sum +swap [Scale.sum (I := k.I)]
      intro j
      simp only [c.good.comm _ j]
      have e := (c.pair_flag (k.t j) (by legal) (fun _ => (c.good.t ..).2) p m (hf j)).mul_left
        (c.good.w j).2
      tally_trop +ring only [e]

theorem chi_lower (pay : z.PaysFor H E bank) {a} (p : a ≤ 0) (m : a ≼ₐ[z.b.val] 1)
    (hf : ∀ i, (F i).Within a 0) :
    k.interaction (fun i j => dot (F i) (F j)) - bank ≤ₐ[z.b] z.chi := by
  unfold chi
  trop only [c.interaction p m hf,pay.fee]

end Code

/-- The local mill properties needed of a staircase. -/
structure StairFlag (z : Mill B V) (v : G.R) (l : ℝˢ) (X : V.Flag) : Prop where
  low : l ≤ 0
  small : l ≼ₐ[z.b.val] 1
  fits : X.Within l 0
  bill : z.chi ≤ₐ[z.b] v * X.lift z.sale
  cheap {t} : l < t → t ≤ 0 → z.a.Cheap (X.cut t)
  det {t} : l < t → t ≤ 0 → ∀ U,
    z.det U - v * G.res t * B.len U ≤ₐ[z.b]
      z.det (X.cut t) - v * G.res t * B.len (X.cut t)

include z in
theorem sale_top : z.sale ⊤ = 0 := by
  simp only [sale,z.energy_top,Book.kol,top_sup_eq, Good.len z]
  tally_cash

namespace Code

variable (c : z.Code k F)
variable {H E : Levy V} {bank : G.R}
include c

theorem sale (pay : z.PaysFor H E bank) {V} (cheap : z.a.Cheap V) :
    z.sale V ≤ₐ[z.b] -E.rate V + Scale.sum (fun i =>
      k.w i * (mom (F i) V - mom (F i) ⊤)) := by
  have e := c.kol (fun _ => 1) (by legal) (fun _ => by trop) V
  simp only [one_mul,mul_one] at e
  unfold Mill.sale
  trop only [e,pay.energy V cheap]

variable (pay : z.PaysFor H E bank)
variable {l : ℝˢ} {X : V.Flag} (st : z.StairFlag k.bid l X)
include pay st

theorem earn : z.chi ≤ₐ[z.b] k.bid * (-E.cost X + k.hit F X) := by
  refine st.bill.trans (AlmostLE.mul_left_nonneg ?_ c.good.bid.1 c.good.bid.2)
  have ml : G.Mod l := by rtrop only [st.small]
  have : Legal F := c.legal_flags
  simp_rw [Kite.hit, Levy.cost, dot_lift, lift_neg_window st.fits st.low z.sale,
    lift_neg_window st.fits st.low E.rate, fun i => lift_neg_window st.fits st.low (mom (F i))]
  layer t
  split
  · rename_i ht
    rw [sale_top, E.top, sub_zero, sub_zero]
    exact Or.inr ⟨c.sale pay (st.cheap ht.1 ht.2),by trop only [ht,st.small]⟩
  · left
    tally_cash

theorem prox {Y} (hy : Y.Within l 0) :
    k.potential F H X ≤ₐ[z.b] k.potential F H Y := by
  have ml : G.Mod l := by rtrop only [st.small]
  have : Legal F := c.legal_flags
  unfold Kite.potential Levy.cost
  rw [Quad.norm l ml st.fits st.low,Quad.norm l ml hy st.low]
  simp_rw [dot_lift]
  layer t
  split
  · rename_i ht
    refine Or.inr ⟨?_,by trop only [ht,st.small]⟩
    rw [Quad.weight_eq l ml ht.1 ht.2, z.defect_eq, z.defect_eq]
    tally_trop +ring only [c.det (X.cut t),c.det (Y.cut t),
      pay.height (X.cut t),pay.height (Y.cut t),st.det ht.1 ht.2 (Y.cut t)]
  · rename_i ht
    left
    have eq : X.cut t = Y.cut t := by
      rcases le_or_gt t l with h|h
      · rw [st.fits.low h,hy.low h]
      · have h' : 0 < t := lt_of_not_ge fun g => ht ⟨h,g⟩
        rw [st.fits.high h',hy.high h']
    rw [eq]

theorem root (fit : ∀ i, (F i).Within l 0) :
    k.Wins z.b F H E l 0 bank X :=
  Kite.root c.good st.low st.small c.legal_flags fit st.fits
    (fun _ => c.prox pay st)
    ((c.chi_lower pay st.low st.small fit).trans (c.earn pay st))

end Code
end Mill
end OAI.NumberTheory.RankCircuits.MW
