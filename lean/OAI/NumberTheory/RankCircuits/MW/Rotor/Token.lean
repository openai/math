/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Cut

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

variable (S) (x : C.Loop)

def flash (z : Ink) : S.V.Aut := C.play S.s (C.lamp x z)
@[legal] theorem legal_flash : Legal (flash S) := by unfold flash; legal

@[simp] theorem flash_zero : flash S x 0 = 1 := by
  rw [flash,lamp_zero,play_one S.live]

def refCut (z : Ink) (U : S.V.Sub) : S.V.Sub :=
  Book.Label.hi (C.play S.s (C.draw x (lead C.E (-z) 1))).hom
    (C.play S.s (C.draw x (tail C.E (-z) 1))).hom U
@[legal] theorem legal_refCut : Legal (refCut S) := by unfold refCut; legal

variable {S}

/-- A record's placement and cut. -/
structure Token (z : Ink) (U : S.V.Sub) : Prop where
  mark : R.Mark z
  cost : S.height U.flag ≺ₐ[R.B] R.p
  stingy : R.Stingy x U.flag 1

variable {R x} {z w : Ink} {U W : S.V.Sub}

theorem Stingy.cocycle (h : R.Stingy x U.flag 1) (m : R.Mark z) (k : R.Mark w) :
    R.Like ((flash S x z).image ((flash S x w).image U)) ((flash S x (z+w)).image U) := by
  unfold Like flash
  rw [flag_move,flag_move,flag_move,← Iso.move_mul,← play_mul S.live (m.works _) (k.works _)]
  have eq : C.lamp x z * C.lamp x w = C.draw x (dye C.E z * dye C.E w) := by
    standardize; rfl
  rw [eq]

  refine h.compare (m.main.ratio.mul k.main.ratio) (m.add k).main.ratio
    (eq ▸ (m.quiet x).mul (k.quiet x)) ((m.add k).quiet x) ?_ ?_
  · rw [show ((1+1:ℕˢ):ℝˢ) = 2 by standardize; norm_num]
    rtrop
  · rw [show ((1:ℕˢ):ℝˢ) = 1 by standardize; simp]
    rtrop

theorem Stingy.cancel (h : R.Stingy x U.flag 1) (m : R.Mark z) :
    R.Like ((flash S x z).image ((flash S x (-z)).image U)) U := by
  simpa [show z + -z = 0 by standardize; simp] using h.cocycle m m.neg

namespace Token

variable (u : R.Token x z U)
include u

theorem reference :
    S.height (refCut S x z U).flag ≺ₐ[R.B] R.p ∧
    R.Like (refCut S x z U) ((flash S x (-z)).image U) := by
  let a := C.play S.s (C.draw x (lead C.E (-z) 1))
  let b := C.play S.s (C.draw x (tail C.E (-z) 1))
  have g := u.mark.neg.flight x (n:=1) (by standardize; simp) (by standardize; simp)
    (by rw [show ((1:ℕˢ):ℝˢ) = 1 by standardize; simp]; trop)
  have w : R.Stingy x U.flag (R.spin 1) := by
    simpa [spin,show ((1:ℕˢ):ℝˢ) = 1 by standardize; simp] using u.stingy
  have eq : (refCut S x z U).flag = Split.up a b U.flag := by
    unfold refCut; rw [Book.Label.hi_eq,Split.up,←flag_move,←flag_move]
    ext t : 1; simp; split_ifs <;> simp [a,b]

  unfold Like; rw [eq,flag_move]
  exact ⟨(g.modest w ⟨zero_le_one,by trop⟩ (flag_box _) u.cost).1,g.plus w⟩

theorem in_cost : (baseLabel S).d U ≺ₐ[R.B] R.p := by
  have s := u.cost
  unfold Stage.height at s; rw [flag_cost] at s
  rtrop only [s,deg_rate U,R.high]

theorem ref_cost : (baseLabel S).d (refCut S x z U) ≺ₐ[R.B] R.p := by
  have s := u.reference.1
  unfold Stage.height at s; rw [flag_cost] at s
  rtrop only [s,deg_rate (refCut S x z U),R.high]

theorem cheap : (baseLabel S).Cheap U :=
  show (baseLabel S).d U ≼ₐ[S.D.r] 1 by rtrop only [u.in_cost,R.high]

theorem restore :
    R.Like ((flash S x z).image (refCut S x z U)) U :=
  (u.reference.2.move _).trans (u.stingy.cancel u.mark)

/-- Reference in another gauge. -/
theorem opp (m : R.Mark w) :
    R.Like ((flash S x w).image (refCut S x z U)) ((flash S x (w-z)).image U) := by
  rw [show w-z=w+(-z) by standardize; simp [sub_eq_add_neg]]
  exact (u.reference.2.move _).trans (u.stingy.cocycle m u.mark.neg)

theorem join (v : R.Token x w W) :
    S.D.book.len ((flash S x (w-z)).image U ⊔ W) =ₐ[R.B]
      S.D.book.len (refCut S x z U ⊔ refCut S x w W) := by
  refine ((u.opp v.mark).sup v.restore).symm.trans ?_
  unfold Book.len
  rw [← Hom.image_sup, Iso.dim_image]
  trop -triggers only

/-- Reference aligns with inverse of short ratio, as used for decoding. -/
theorem pull {a : Card C.E} (r : Ratio 2 z a) (q : C.Quiet S.k.f (C.draw x a)) :
    R.Like ((C.play S.s (C.draw x a)).hom.preimage U) (refCut S x z U) := by
  refine Like.trans ?_ u.reference.2.symm
  have e : C.Works (C.draw x a) := ⟨q.mono (by trop),r.bright _⟩
  rw [Iso.preimage_eq]
  change R.Like ((C.play S.s (C.draw x a))⁻¹ |>.image U) _
  have eq : (C.draw x a)⁻¹ = C.draw x a⁻¹ := by standardize; rfl
  rw [←play_inv S.live e, eq]
  unfold Like; rw [flag_move,flag_move]
  exact u.stingy.compare r.inv u.mark.neg.main.ratio (eq ▸ q.inv) (u.mark.neg.quiet _)
    (by rw [show ((2:ℕˢ):ℝˢ) = 2 by standardize; norm_num]; rtrop)
    (by rw [show ((1:ℕˢ):ℝˢ) = 1 by standardize; simp]; rtrop)

theorem undo {V} (e : U = (flash S x z).image V) :
    R.Like (refCut S x z U) V := by
  have h := u.restore
  unfold Like at *
  rw [e] at h ⊢
  simpa only [flag_move,Iso.d₁_move] using h

end Token
