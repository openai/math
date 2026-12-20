/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.ResSlice
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
open Params Chassis Sheets
variable {plain : Bool} (z : Plates plain)

variable [HotPage z] [FlightPage z]
variable {s t : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
include hs hp hm

theorem resY_image_powY (ht : t ≤ s) (surj : (z.resY s t p m).Surjective) (e) :
    (z.resY s t p m).image (z.powY s p m e).range =
      (z.powY t p m e).range := by
  rw [Hom.range, ← Hom.image_comp, z.resY_powY hs hp hm ht, Hom.image_comp,
    Hom.image_top (z.resY ..), surj.range, Hom.image_top]

omit [FlightPage z] [HotPage z] hs hp hm in
theorem resY_image_roll (surj : (z.resY s t p m).Surjective) (b) :
    (z.resY s t p m).image ((z.Y s p m).rollIm b) = (z.Y t p m).rollIm b := by
  rw [Hom.image_rollIm, surj.range]
  rfl

theorem slice_mem_powY (ht : t ≤ s) (et : t.t = s.t)
    {e} {o} {x : (z.Y s p m).El o}
    (h : z.resY s t p m x ∈ₕ (z.powY t p m e).range) :
    (z.radY s p m).slice t.a t.b x ∈ₕ (z.powY s p m e).range := by
  rw [← z.resY_image_powY hs hp hm ht (z.resY_surj_thick hs ht hp hm et)] at h
  apply viaSlice (z.ker_resY hs ht hp hm et) _ h
  intro y hy
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy

  rw [← Hom.comp_apply, ← RadialView.slice_intertwine
    (fun a => (z.radY_powY hs hp hm e a).symm), Hom.comp_apply]
  exact Hom.apply_mem_range ..

omit [FlightPage z] in
theorem slice_mem_roll (ht : t ≤ s) (et : t.t = s.t)
    {b} {o} {x : (z.Y s p m).El o}
    (h : z.resY s t p m x ∈ₕ (z.Y t p m).rollIm b) :
    (z.radY s p m).slice t.a t.b x ∈ₕ (z.Y s p m).rollIm b := by
  rw [← z.resY_image_roll (z.resY_surj_thick hs ht hp hm et)] at h
  exact viaSlice (z.ker_resY hs ht hp hm et) (fun _ => Hom.apply_mem_rollIm _) h

theorem slice_powY_le {a b} (c : s.Cell a b) {e : ℕˢ} {h} (mh : z.G.Mod h)
    (le : h * b ≤ₐ[z.sharp.v] z.fare p e - s.t * p.log * m.flag) :
    ((z.radY s p m).slice a b).image (z.powY s p m e).range ≤
      (z.Y s p m).rollIm (z.G.res h) := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rcases c.2.1.eq_or_lt with rfl|lt
  · simp [RadialView.slice]
  obtain ⟨t,ts,et,rfl,rfl⟩ : ∃ t ≤ s, t.t = s.t ∧ t.a = a ∧ t.b = b :=
    ⟨_,s.trim_le a b,s.trim_t ..,c.trim lt⟩

  apply z.slice_mem_roll hs hp hm ts et
  rw [← et] at le
  apply z.powY_range_le (hs.mono ts) hp hm mh le
  rw [← z.resY_image_powY hs hp hm ts (z.resY_surj_thick hs ts hp hm et)]
  exact Hom.mem_image_of_mem _ hy

theorem slice_le_powY {a b} (c : s.Cell a b) {e : ℕˢ} {h} (mh : z.G.Mod h)
    (le : z.fare p e + s.t * p.log * m.flag ≤ₐ[z.sharp.v] h * a) :
    ((z.radY s p m).slice a b).image ((z.Y s p m).rollIm (z.G.res h)) ≤
      (z.powY s p m e).range := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rcases c.2.1.eq_or_lt with rfl|lt
  · simp [RadialView.slice]
  obtain ⟨t,ts,et,rfl,rfl⟩ : ∃ t ≤ s, t.t = s.t ∧ t.a = a ∧ t.b = b :=
    ⟨_,s.trim_le a b,s.trim_t ..,c.trim lt⟩
  apply z.slice_mem_powY hs hp hm ts et
  rw [← et] at le
  apply z.le_powY_range (hs.mono ts) hp hm mh le
  exact Hom.apply_mem_rollIm _ hy

end Plates
end OAI.NumberTheory.RankCircuits.Square
