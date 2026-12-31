module

public import OAI.NumberTheory.Langlands.Price.Scan
public import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! The image reading on arrows in the heart. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory
open scoped Ac

variable {C : TriCat.{0}} (P : Price C)
variable {G : Type*} [AddCommGroup G] {v : C → G}

theorem readIm_eq_range (h : IsCharge v) {b : ℝ} {X Y : P.heart b} (f : Mor X Y) :
    P.readIm v b f.unheart = v f.range.obj.1 := by
  have t := Cuts.shortExact_iff.mp f.short_factor
  have r := Cuts.shortExact_iff.mp f.range.short
  obtain ⟨z,hz⟩ := C.exists_susp f.ker.obj.1
  obtain ⟨_,t⟩ := t.rot hz
  let a := f.factor.unheart ≫ f.range.incl.unheart
  have eq : a = f.unheart := congrArg Mor.unheart f.factor_incl
  obtain ⟨_,u⟩ := C.coneObj_tri a
  have cut : P.IsCut (b + 1) z (C.coneObj a) f.range.quot.1 :=
    ⟨(P.high_susp hz).mpr f.ker.obj.2.1, f.range.quot.2.2, t.oct_ext r u⟩
  rw [← eq, readIm, h.iso cut.lower.some, h r.ext, add_sub_cancel_right]

theorem readIm_post (h : IsCharge v) {b : ℝ} {X X' Y Z : P.heart b}
    {f : Mor X Y} {f' : Mor X' Y} (he : f.range = f'.range) (g : Mor Y Z) :
    P.readIm v b (f ≫ₐ g).unheart = P.readIm v b (f' ≫ₐ g).unheart := by
  rw [P.readIm_eq_range h, P.readIm_eq_range h, Mor.range_seq, Mor.range_seq, he]

theorem readIm_epi (h : IsCharge v) {b : ℝ} {X Y Z : P.heart b}
    {f : Mor X Y} (hf : f.Epic) (g : Mor Y Z) :
    P.readIm v b (f ≫ₐ g).unheart = P.readIm v b g.unheart := by
  rw [P.readIm_eq_range h, P.readIm_eq_range h, hf.range_seq]

theorem readIm_mono (h : IsCharge v) {b : ℝ} {X Y Z : P.heart b}
    (f : Mor X Y) {g : Mor Y Z} (hg : g.Monic) :
    P.readIm v b (f ≫ₐ g).unheart = P.readIm v b f.unheart := by
  rw [P.readIm_eq_range h, P.readIm_eq_range h,
    ← h.iso (f ≫ₐ g).quotKerIsoRange.unheart,
    ← h.iso f.quotKerIsoRange.unheart, hg.ker_seq]

end OAI.NumberTheory.Langlands.Price
