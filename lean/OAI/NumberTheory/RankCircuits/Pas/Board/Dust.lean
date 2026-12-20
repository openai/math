/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Density

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

lemma rank_add (f g : X.End) : (f+g).rank ≤ f.rank + g.rank := by
  have h : (f+g).range ≤ f.range ⊔ g.range := by
    rw [Obj.Sub.le_iff]
    intro y hy; obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    rw [Hom.add_apply]
    exact Obj.Sub.add_mem _
      (Obj.Sub.le_iff.mp le_sup_left (f.apply_mem_range _))
      (Obj.Sub.le_iff.mp le_sup_right (g.apply_mem_range _))
  apply (Obj.Sub.dim_mono h).trans
  rw [Hom.rank,Hom.rank, ← Obj.Sub.dim_inf_add_sup]
  exact le_add_of_nonneg_left (Obj.Sub.dim_nonneg _)

lemma rank_mul_left (f g : X.End) : (f*g).rank ≤ g.rank := by
  have h : (f*g).range ≤ f.image g.range := by
    rw [Obj.Sub.le_iff]
    intro y hy; obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    rw [Hom.mul_apply]
    exact Hom.mem_image.mpr ⟨_,g.apply_mem_range _,rfl⟩
  exact (Obj.Sub.dim_mono h).trans (f.dim_image_le _)


lemma rank_mul_right (f g : X.End) : (f*g).rank ≤ f.rank := by
  apply Obj.Sub.dim_mono
  rw [Obj.Sub.le_iff]
  intro y hy; obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  rw [Hom.mul_apply]
  exact f.apply_mem_range _

def Dust (f g : X.End) : Prop :=
  (f-g).rank / X.dim ≺ₐ[G.res (Q 1000000)] 1

namespace Dust
variable {f g h f' g' : X.End}

lemma refl (f : X.End) : Dust f f := by unfold Dust; rw [sub_self,end_rank_zero]; trop

lemma of_eq (e : f = g) : Dust f g := e ▸ refl _

lemma trans (h₁ : Dust f g) (h₂ : Dust g h) : Dust f h := by
  unfold Dust at *
  rw [← sub_add_sub_cancel f g h]
  trop only [h₁,h₂,rank_add (f-g) (g-h),Hom.rank_nonneg ((f-g)+(g-h)),X.dim_nonneg]

lemma mul_left (d : Dust f g) (h : X.End) : Dust (h*f) (h*g) := by
  unfold Dust at *
  rw [← mul_sub]
  trop only [d,rank_mul_left h (f-g),Hom.rank_nonneg (h*(f-g))]

lemma mul_right (d : Dust f g) (h : X.End) : Dust (f*h) (g*h) := by
  unfold Dust at *
  rw [← sub_mul]
  trop only [d,rank_mul_right (f-g) h,Hom.rank_nonneg ((f-g)*h)]

lemma symm (d : Dust f g) : Dust g f := by
  have h := d.mul_left (-1)
  unfold Dust at *
  rwa [←mul_sub,neg_one_mul,neg_sub] at h

lemma mul (d : Dust f g) (d' : Dust f' g') : Dust (f*f') (g*g') :=
  (d.mul_right _).trans (d'.mul_left _)


lemma add (d : Dust f g) (d' : Dust f' g') : Dust (f+f') (g+g') := by
  exact Dust.trans (g := g+f')
    (by simpa only [Dust,add_sub_add_right_eq_sub] using d)
    (by simpa only [Dust,add_sub_add_left_eq_sub] using d')

lemma of_small (hG : G.Mod (Q 1000000)) {r : ℝˢ}
    (h : f.rank = X.dim * G.res r)
    (hr : r ≺ₐ[Q 1000000] 1) :
    Dust f 0 := by
  unfold Dust
  rw [sub_zero,h]
  have : G.res r ≺ₐ[G.res (Q 1000000)] 1 := by rtrop only [hr,hG]
  trop only [this]

/-- Transport multiplication through a small conjugacy defect. -/
lemma chain {a : X.End}
    (d : Dust (a*f) (g*a)) (d' : Dust (a*f') (g'*a)) :
    Dust (a*(f*f')) ((g*g')*a) := by
  rw [← mul_assoc, mul_assoc g]
  exact (d.mul_right _).trans (by rw [mul_assoc]; exact d'.mul_left _)

end Dust
end OAI.NumberTheory.RankCircuits.Pas
