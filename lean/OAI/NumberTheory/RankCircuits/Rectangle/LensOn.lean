/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.SlicePower
public import OAI.NumberTheory.RankCircuits.Rectangle.LensPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
open Params Chassis Sheets
variable {plain : Bool} (z : Plates plain)

variable [HotPage z] [LensPage z]
variable {s t S T : Slot} {p : HPrime} {k : ℕˢ}
variable (h : z.Pairing s t p k)
variable (hS : z.Live S) (ls : s ≤ S) (hT : z.Live T) (lt : t ≤ T)
include h


section
include hS ls

omit [LensPage z] in
theorem loOn_slice :
    (z.loOn s t S p).comp ((z.radY S p .canon).slice s.a s.b) =
      z.loOn s t S p := by
  rw [loOn, Hom.comp_assoc, z.resY_slice hS ls h.has z.valid_canon]

theorem loOn_surj : (z.loOn s t S p).Surjective :=
  (z.lo_surj h).comp (z.resY_surj_canon hS ls h.has)

omit [LensPage z] in
theorem loOn_ey {w} (hw : z.Width w) :
    (z.loOn s t S p).comp (z.ey S p w) = (z.lo s t p).comp (z.ey s p w) := by
  rw [loOn, Hom.comp_assoc, z.resY_ey hS ls h.has hw]

end


section
include hT lt

omit [LensPage z] in
theorem hiOn_slice :
    (z.hiOn s t T p).comp ((z.radY T p .canon).slice t.a t.b) =
      z.hiOn s t T p := by
  rw [hiOn, Hom.comp_assoc, z.resY_slice hT lt h.has z.valid_canon]

theorem hiOn_surj : (z.hiOn s t T p).Surjective :=
  (z.hi_surj h).comp (z.resY_surj_canon hT lt h.has)

omit [LensPage z] in
theorem hiOn_ey {w} (hw : z.Width w) :
    (z.hiOn s t T p).comp (z.ey T p w) = (z.hi s t p).comp (z.ey t p w) := by
  rw [hiOn, Hom.comp_assoc, z.resY_ey hT lt h.has hw]

end


omit [HotPage z] in
theorem le_loOn_ker (S) :
    (z.Y S p .canon).rollIm (z.G.res ((t.t + s.t) * p.log / t.a)) ≤
      (z.loOn s t S p).ker := by
  intro _ x hx
  rw [loOn, Hom.mem_ker, Hom.comp_apply, ← Hom.mem_ker]
  exact z.le_lo_ker h (Hom.apply_mem_rollIm _ hx)

include hS ls in
theorem slice_loOn_ker_le (e : s.t = S.t) :
    ((z.radY S p .canon).slice s.a s.b).image (z.loOn s t S p).ker ≤
      (z.Y S p .canon).rollIm (z.G.res ((t.t - s.t) * p.log / t.b)) := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [loOn, Hom.mem_ker, Hom.comp_apply, ← Hom.mem_ker] at hy
  exact z.slice_mem_roll hS h.has z.valid_canon ls e (z.lo_ker_le h hy)

section
variable [FlightPage z]
include hT lt

theorem le_hiOn_ker {e : ℕˢ}
    (g : (s.t + t.t / (p.num ^ k)) * p.log ≤ₐ[z.sharp.v] z.fare p e) :
    (z.powY T p .canon e).range ≤ (z.hiOn s t T p).ker := by
  intro _ x hx
  rw [hiOn, Hom.mem_ker, Hom.comp_apply, ← Hom.mem_ker]
  apply z.le_hi_ker h g
  rw [← z.resY_image_powY hT h.has z.valid_canon lt (z.resY_surj_canon hT lt h.has)]
  exact Hom.mem_image_of_mem _ hx


theorem slice_hiOn_ker_le (et : t.t = T.t) {e : ℕˢ}
    (g : z.fare p e ≤ₐ[z.sharp.v] (s.t - t.t / (p.num ^ k)) * p.log) :
    ((z.radY T p .canon).slice t.a t.b).image (z.hiOn s t T p).ker ≤
      (z.powY T p .canon e).range := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [hiOn, Hom.mem_ker, Hom.comp_apply, ← Hom.mem_ker] at hy
  exact z.slice_mem_powY hT h.has z.valid_canon lt et (z.hi_ker_le h g hy)

end

include hS ls hT lt

theorem lensOn_ey {w} (hw : z.Width w) :
    (z.loOn s t S p).comp (z.ey S p w) = (z.hiOn s t T p).comp (z.ey T p w) := by
  rw [z.loOn_ey h hS ls hw, z.hiOn_ey h hT lt hw, z.lo_ey h hw]

theorem beam_commOn [FlightPage z] {A B}
    (ha : z.OkLocal (p := p) A) (hb : z.OkLocal B)
    (ca : z.Coherent A) (cb : z.Coherent B)
    (co : ∀ v σ, A v σ = B v (z.k.asHigh v k σ)) :
    (z.beam s t p A B).comp (z.loOn s t S p) =
      (z.loOn s t S p).comp (z.fly S p .canon .canon A) ∧
    (z.beam s t p A B).comp (z.hiOn s t T p) =
      (z.hiOn s t T p).comp (z.fly T p .canon .canon B) := by

  obtain ⟨e,f⟩ := z.beam_comm h ha hb ca cb co
  have m := z.valid_canon
  constructor
  · rw [loOn, ← Hom.comp_assoc, e, Hom.comp_assoc, Hom.comp_assoc,
      z.resY_fly hS ls h.has m m (z.flies_coherent ha ca le_rfl le_rfl S)]
  · rw [hiOn, ← Hom.comp_assoc, f, Hom.comp_assoc, Hom.comp_assoc,
      z.resY_fly hT lt h.has m m (z.flies_coherent hb cb le_rfl le_rfl T)]

end Plates
end OAI.NumberTheory.RankCircuits.Square
