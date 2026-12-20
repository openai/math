/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Radix
public import OAI.NumberTheory.RankCircuits.Weave.Trailing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


open HX.Obj

section

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

/-- Two-grade contraction. -/
structure Fork (f : CutMap Z X) (g : CutMap Z Y) : Prop where
  dim (U) : (f U).dim + (g U).dim = U.dim

namespace Fork

variable {f : CutMap Z X} {g : CutMap Z Y} (h : Fork f g) (U V : Z.Flag)
include h

theorem leak (S T) :
    (f S).leak (f T) + (g S).leak (g T) ≤ S.leak T := by
  have F : f S ⊔ f T ≤ f (S ⊔ T) :=
    sup_le (f.mono le_sup_left) (f.mono le_sup_right)
  have H : g S ⊔ g T ≤ g (S ⊔ T) :=
    sup_le (g.mono le_sup_left) (g.mono le_sup_right)
  rw [Sub.leak_eq,Sub.leak_eq,Sub.leak_eq]
  cash only [Sub.dim_mono F,Sub.dim_mono H,h.dim T,h.dim (S ⊔ T)]

theorem over :
    (f.map U).over (f.map V) + (g.map U).over (g.map V) ≤ U.over V := by
  layer t
  exact h.leak ..

theorem tr : (f.map U).tr + (g.map U).tr = U.tr := by
  layer t

  rw [←f.map_zero,←g.map_zero]
  simp only [CutMap.cut_map]
  cash only [h.dim (U.cut t),h.dim ((0 : Z.Flag).cut t)]

theorem owe (b) :
    (f.map U).owe (f.map V) b + (g.map U).owe (g.map V) b ≤ U.owe V b := by
  rw [Flag.owe_eq_val,Flag.owe_eq_val,Flag.owe_eq_val,←f.map_shift,←g.map_shift]
  exact h.over ..

open Trailing in
theorem d_sq :
    (f.map U).d (f.map V) ^ 2 + (g.map U).d (g.map V) ^ 2 ≤ U.d V ^ 2 := by
  have := ((trails_d (f.map U).fits_same (f.map V).fits_same).add
    (trails_d (g.map U).fits_same (g.map V).fits_same)).ale (trails_d U.fits_same V.fits_same)
    (fun t _ _ => by
      rw [add_add_add_comm]
      rtrop only [add_le_add (h.owe U V t) (h.owe V U t)])
  rtrop only [this]

end Fork
end

namespace Station.Radix

variable {z : Station} {p : HPrime} {w y x : ℝˢ}
variable (r : z.Radix p w y x)


abbrev front (_r : z.Radix p w y x) := z.vx w x 1
abbrev rear (_r : z.Radix p w y x) := z.vx y x (z.shiftCode p w)

theorem exhausted (U) : r.front.pass ⊤ (r.rear.pass ⊤ U) = ⊤ := by
  unfold Hom.pass
  rw [Hom.image_top, Hom.image_top]
  rw [eq_top_iff]
  intro i v _
  obtain ⟨t,rfl⟩ := r.copair.2 v
  rw [Hom.copair_apply]
  have L : r.rear.range ≤ r.rear.range ⊔ U := le_sup_left
  refine Sub.mem_sup.mpr ⟨_,r.front.apply_mem_range _,_,L (r.rear.apply_mem_range _),rfl⟩

theorem length (U) :
    (r.front.preimage (r.rear.pass ⊤ U)).dim + (r.rear.preimage U).dim = U.dim := by
  have a := r.rear.dim_stop_pass ⊤ U
  have b := r.front.dim_stop_pass ⊤ (r.rear.pass ⊤ U)
  rw [r.exhausted] at b
  simp only [Hom.stop, top_inf_eq, Sub.dim_top] at a b
  have h : (z.V x).dim = (z.V w).dim + (z.V y).dim := by
    rw [z.dim_V r.width,z.dim_V r.head,z.dim_V r.tail, r.sum,
      Scale.res_add (by trop) (by trop)]
  cash only [a,b,h]

def headGrade : CutMap (z.V x) (z.V w) where
  toFun U := r.front.preimage (r.rear.pass ⊤ U)
  mono _ _ le := r.front.preimage_mono (r.rear.pass_mono le_rfl le)
  legal := by legal
  top := by rw [Hom.pass,sup_top_eq,Hom.preimage_top]
  bot := by

    have h := r.length ⊥
    rw [Sub.dim_bot,add_eq_zero_iff_of_nonneg (Sub.dim_nonneg _) (Sub.dim_nonneg _)] at h
    exact Sub.dim_eq_zero.mp h.1

def tailGrade : CutMap (z.V x) (z.V y) := r.tail_injective.cutMap

theorem fork : Fork r.headGrade r.tailGrade := ⟨r.length⟩

@[legal] theorem legal_headGrade :
    Legal (fun p w y x (r : z.Radix p w y x) => r.headGrade) := by
  unfold headGrade front rear; legal

@[legal] theorem legal_tailGrade :
    Legal (fun p w y x (r : z.Radix p w y x) => r.tailGrade) := by
  unfold tailGrade; legal

theorem headGrade_apply (U) : r.headGrade U = r.front.preimage (r.rear.pass ⊤ U) := rfl
theorem tailGrade_apply (U) : r.tailGrade U = r.rear.preimage U := rfl

end Station.Radix
end OAI.NumberTheory.RankCircuits.Square
