module
public import OAI.NumberTheory.RankCircuits.Ukulele.Mix

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open NSA Growth HX
variable {z : Station} {p : z.Scope}

namespace Spool
variable (s : Spool p)

/-- Digit stability for short tag-respecting matrices implies stability
under running any integral tag-respecting matrix, by suitable choice of representative
and since wheel itself preserves U by the criterion. -/
theorem stable {I : NSA.Obj.{0}} (tag : z.L ⟶ᵢ I) (w : Label tag s.wheel)
    (U : (z.V p.w).Sub)
    (k : ∀ B, z.Pass p.w p.double B → Label tag B →
      (z.vx p.w p.double B).image U ≤ (p.wind p.width).image (U.prod U))
    {A} (a : z.OK A) (h : Label tag A) :
    (s.run A).image U ≤ U := by
  obtain ⟨B,c,b,i⟩ := s.along tag w a h
  rw [s.run_eq a b c, Hom.image_le_iff]
  intro x m
  obtain ⟨y,n,e⟩ := Hom.mem_image.mp (Hom.map_mem (k _ b i) m)
  rw [hear, Hom.comp_apply, ← e, ear_wind]
  obtain ⟨f,g⟩ := HX.Obj.Sub.mem_prod.mp n
  refine U.add_mem f ?_
  have v : z.Pass p.w p.double s.wheel := ⟨p.width,by trop,s.ok, by trop [s.thin]⟩
  have r := Hom.map_mem (k _ v w) g
  have l : p.wind p.width ((z.vx p.w p.w s.wheel y.snd).pair 0) =
      z.vx p.w p.double s.wheel y.snd := by
    rw [← Zone.val_inj,p.wind_val,z.vx_val v]
    simp [Station.Scope.raise,z.vx_val (s.pass p.width)]
  rw [← l,HX.Obj.Iso.apply_mem_image] at r
  simpa using r

end Spool
end OAI.NumberTheory.RankCircuits.Square.Uke
