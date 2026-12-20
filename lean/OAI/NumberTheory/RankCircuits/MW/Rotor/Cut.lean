/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Flight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

section
variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {V : H.Obj} (U W : V.Sub)

theorem flag_box : U.flag.box 1 := U.flag_within.mono (by norm_num) le_rfl

theorem flag_cross (f : V.Sub → V.Sub → G.R) (fb : f ⊥ ⊥ = 0) (l : Legal f := by legal) :
    U.flag.cross W.flag f = f U W := by
  have h : f U W = lineInt 0 1 (fun _ => f U W) := by
    rw [lineInt_const zero_le_one]; simp
  rw [h]; layer t
  rcases le_or_gt t 0 with lo|lo
  · simp [lo,lo.not_gt,(lo.trans zero_le_one).not_gt]
  · rcases le_or_gt t 1 with hi|hi
    · simp [lo,lo.not_ge,hi,hi.not_gt,fb]
    · simp [lo,lo.not_ge,hi,hi.not_ge,fb]

theorem flag_cost (e : Levy V) : e.cost U.flag = e.rate U :=
  flag_cross U U (fun T _ => e.rate T) e.bot

theorem flag_d₁ : U.flag.d₁ W.flag = U.leak W + W.leak U :=
  congrArg₂ (·+·) (flag_cross _ _ Sub.leak (by simp)) (flag_cross _ _ Sub.leak (by simp))

theorem flag_move (i : V.Aut) : (i.image U).flag = i.move U.flag := by
  ext t : 1
  rw [Sub.cut_flag,Iso.cut_move,Sub.cut_flag]
  split_ifs <;> simp

end

open Stage Book

def Like (U W : S.V.Sub) := U.flag.d₁ W.flag / S.V.dim ≺ₐ[R.B] 1

variable {R} {U W : S.V.Sub}

theorem Like.symm (h : R.Like U W) : R.Like W U := by
  unfold Like; rw [Flag.d₁_comm]; exact h

theorem Like.trans (h : R.Like U W) {T} (i : R.Like W T) : R.Like U T := relay h i


theorem Like.move (h : R.Like U W) (i : S.V.Aut) : R.Like (i.image U) (i.image W) := by
  unfold Like; rw [flag_move,flag_move,Iso.d₁_move]; exact h

theorem Like.leak (h : R.Like U W) : S.D.book.leak U W ≺ₐ[R.B] 1 := by
  unfold Like at h
  rw [flag_d₁,add_div,S.dim] at h
  change S.D.book.leak U W + S.D.book.leak W U ≺ₐ[R.B] 1 at h
  trop -triggers only [h,S.D.book.leak_nn U W,S.D.book.leak_nn W U]

private theorem triangle (U W T : S.V.Sub) :
    S.D.book.leak U T ≤ S.D.book.leak U W + S.D.book.leak W T := by
  unfold leak; rw [←add_div]; exact div_le_div_of_nonneg_right (Sub.leak_triangle ..) S.D.unit_pos.le

theorem Like.left (h : R.Like U W) (T) :
    S.D.book.leak U T =ₐ[R.B] S.D.book.leak W T := by
  trop -triggers only [triangle U W T,triangle W U T,h.leak,h.symm.leak]

theorem Like.right (h : R.Like U W) (T) :
    S.D.book.leak T U =ₐ[R.B] S.D.book.leak T W := by
  trop -triggers only [triangle T W U,triangle T U W,h.leak,h.symm.leak]

theorem Like.join (h : R.Like U W) (T) :
    S.D.book.len (U ⊔ T) =ₐ[R.B] S.D.book.len (W ⊔ T) := by
  have l := h.left T
  rw [leak_sup,leak_sup] at l
  trop -triggers only [l]

theorem Like.sup (h : R.Like U W) {T V} (j : R.Like T V) :
    S.D.book.len (U ⊔ T) =ₐ[R.B] S.D.book.len (W ⊔ V) := by
  refine (h.join _).trans ?_
  rw [sup_comm,sup_comm W]
  exact j.join W

/-- Arithmetic base label. -/
abbrev baseLabel (S : Stage C.z) := S.label 0

theorem deg_rate (U : S.V.Sub) :
    (baseLabel S).d U =ₐ[S.D.r] -S.levy.rate U := by
  unfold baseLabel label; rw [S.adel_zero]; exact S.rate U

theorem cheap {D} (m : S.Modest D) :
    (S.label D).Cheap U ↔ (baseLabel S).Cheap U :=
  (m.tint_to S.modest_zero).cheap _

theorem cheap_image (h : (baseLabel S).Cheap U)
    {D D' : Tariff C.k} (d : S.Modest D) (e : S.Modest D') {f}
    (a : (S.label D).Arrow (S.label D') f) :
    (baseLabel S).Cheap (f.image U) :=
  (cheap e).mp <| d.balanced.solid.image e.balanced.solid a ((cheap d).mpr h)

theorem cheap_sign (h : (baseLabel S).Cheap U)
    {v} {D} (d : S.Modest D) (s : C.Sign D v) :
    (baseLabel S).Cheap ((C.listen S.s v).image U) :=
  cheap_image h S.modest_zero d (Sign.transfer S.modest_zero d (by rwa [sub_zero]))


theorem Mark.cheap (x : C.Loop) {z} (m : R.Mark z) (h : (baseLabel S).Cheap U) :
    (baseLabel S).Cheap ((C.play S.s (C.lamp x z)).image U) := by
  rw [(m.works _).sound S.live]
  exact cheap_sign h (modestPost m.mod) (C.sign_lamp x m.main)

theorem lite_price {a} (p : S.Lite a) : C.u.Mod (Tariff.logHt a / C.n) := by
  unfold Lite at p; trop

theorem lite_soft {a} (p : S.Lite a) : C.Soft (C.const a) := C.quiet_const (lite_price p)

theorem scalar_leak {a} (p : S.Lite a) (h : (baseLabel S).Cheap U) :
    S.D.book.leak ((C.listen S.s (C.const a)).image U) U ≺ₐ[S.D.r] 1 := by
  rw [listen_const S.live (lite_price p)]
  have ub : S.D.book.leak ((S.sv a).image U) U ≤ₐ[S.D.r] 0 := by
    unfold baseLabel label at h; rw [S.adel_zero] at h
    have s := S.scalar_loss h p.price
    change _ / S.V.dim ≤ₐ[S.D.r] 0 at s
    rw [S.dim] at s; exact s
  change S.D.book.leak ((S.sv a).image U) U ≺ₐ[S.D.r] 1
  trop -triggers only [ub,S.D.book.leak_nn ((S.sv a).image U) U]
