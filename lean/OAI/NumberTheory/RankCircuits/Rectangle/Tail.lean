/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Notch
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Tail at order i -/
def tailY (s : Slot) (p : HPrime) (m : Mode) (i : ℕˢ) : (z.Y s p m).Sub :=
  (z.resY s (z.notch s i) p m).ker

@[legal] theorem legal_tailY : Legal z.tailY := by unfold tailY; legal

variable [HotPage z] {s : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
include hs hp hm

theorem tailY_full {i} (h : s.m z.n ≤ i) : z.tailY s p m i = ⊥ := by
  rw [tailY, z.notch_full s h, z.resY_self hs hp hm]
  ext; simp


theorem tailY_anti {i j} (h : i ≤ j) : z.tailY s p m j ≤ z.tailY s p m i := by
  intro _ x hx
  rw [tailY, ← z.resY_comp hs (z.notch_le s j) hp hm (z.notch_mono s h),
    Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, Hom.apply_zero]

theorem fly_tailY {n A} (hn : z.Valid n) (h : z.Flies s p m n A) (i) :
    (z.fly s p m n A).image (z.tailY s p m i) ≤ z.tailY s p n i := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [tailY, Hom.mem_ker, ← Hom.comp_apply, z.resY_fly hs (z.notch_le ..) hp hm hn h,
    Hom.comp_apply, Hom.mem_ker.mp hy, Hom.apply_zero]

end Plates
end OAI.NumberTheory.RankCircuits.Square
