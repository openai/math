/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Slot

theorem cell_of_le {s t : Slot} (h : t ≤ s) : s.Cell t.a t.b := by
  rw [le_def, HB.subset] at h
  exact ⟨h.1.1, t.lt.le, h.1.2⟩

theorem muOn_of_le {s t : Slot} (h : t ≤ s) (e : t.t = s.t) :
    s.muOn t.a t.b = t.mu := by
  rw [(cell_of_le h).muOn, ← e, ← t.muOn_full, t.full.muOn]

end Slot

section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}

theorem RadialView.slice_intertwine {f : X ⟶ₕ Y} {P : RadialView X} {Q : RadialView Y}
    (h : ∀ a, f.comp (P a) = (Q a).comp f) (a b) :
    f.comp (P.slice a b) = (Q.slice a b).comp f := by
  ext x
  have hh c : f (P c x) = Q c (f x) := by simpa using Hom.congr (h c) x
  simp [RadialView.slice, hh]

private theorem ker_eq {f : X ⟶ₕ Y} (hf : f.Surjective) {S : X ⟶ₕ X}
    (e : f.comp S = f) (d : S.rank = Y.dim) : f.ker = S.ker := by
  symm
  apply HX.Obj.Sub.eq_of_le_of_dim_ge
  · intro _ x hx
    rw [← e, Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, Hom.apply_zero]

  · apply le_of_eq
    rw [← hf.rank] at d
    unfold Hom.rank at d
    apply add_right_cancel (b := S.range.dim)
    rw [Hom.dim_ker_add_range, d, Hom.dim_ker_add_range]

/-- Project back membership through a restriction. -/
theorem viaSlice {f : X ⟶ₕ Y} {S : X ⟶ₕ X} {U : X.Sub} {s} {x : X.El s}
    (k : f.ker = S.ker) (stable : ∀ y : X.El s, y ∈ₕ U → S y ∈ₕ U)
    (h : f x ∈ₕ f.image U) : S x ∈ₕ U := by
  obtain ⟨y,hy,e⟩ := Hom.mem_image.mp h
  rw [show S x = S y by rw [← sub_eq_zero, ← S.apply_sub, ← Hom.mem_ker,
    ← k, Hom.mem_ker, f.apply_sub, e, sub_self]]
  exact stable y hy

end

namespace Plates
open Params Chassis Sheets
variable {plain : Bool} (z : Plates plain)

section
variable [ColdPage z]

theorem res_slice {s t} (hs : z.Live s) (ht : t ≤ s) :
    (z.res s t).comp ((z.rad s).slice t.a t.b) = z.res s t := by
  rw [RadialView.slice_intertwine (z.res_rad hs ht),
    (z.rad_on (hs.mono ht)).slice_all, Hom.id_comp]

theorem ker_res [SectionPage z] {s t} (hs : z.Live s) (ht : t ≤ s) (e : t.t = s.t) :
    (z.res s t).ker = ((z.rad s).slice t.a t.b).ker := by
  apply ker_eq (z.res_surj hs ht) (z.res_slice hs ht)
  rw [z.rad_rank_mass hs (Slot.cell_of_le ht), Slot.muOn_of_le ht e,
    z.dim_X_mass (hs.mono ht)]

end


variable [HotPage z]

theorem resY_slice {s t p m} (hs : z.Live s) (ht : t ≤ s) (hp : z.Has p) (hm : z.Valid m) :
    (z.resY s t p m).comp ((z.radY s p m).slice t.a t.b) = z.resY s t p m := by
  rw [RadialView.slice_intertwine (z.resY_radY hs ht hp hm),
    (z.radY_on (hs.mono ht) hp hm).slice_all, Hom.id_comp]

theorem ker_resY {s t p m} (hs : z.Live s) (ht : t ≤ s)
    (hp : z.Has p) (hm : z.Valid m) (e : t.t = s.t) :
    (z.resY s t p m).ker = ((z.radY s p m).slice t.a t.b).ker := by
  apply ker_eq (z.resY_surj_thick hs ht hp hm e) (z.resY_slice hs ht hp hm)
  rw [Hom.rank, z.radY_rank_mass hs hp hm (Slot.cell_of_le ht), Slot.muOn_of_le ht e,
    (z.free_Y_mass (hs.mono ht) hp hm).dim]

end Plates
end OAI.NumberTheory.RankCircuits.Square
