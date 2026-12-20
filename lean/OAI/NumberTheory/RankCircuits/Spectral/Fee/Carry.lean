module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Responsive
public import OAI.NumberTheory.RankCircuits.Flags.Drop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}

theorem Expand.fits (e : Expand S X Y) (x : X.Fits g) : Y.Fits g :=
  let ⟨_,m,b⟩ := x
  ⟨_,m,e.box b⟩

theorem Rise.image (r : Rise g S X Y) (f : V.Aut)
    (m : ∀ k ∈ S, ∃ j ∈ S, ∀ Z, f (k Z) = j (f Z)) :
    Rise g S (f X) (f Y) where
  le := (f.le_iff ..).mpr r.le
  tiny := by rw [f.tr,f.tr]; exact r.tiny
  keep P move join hx := r.keep (fun Z => P (f Z)) (by
    intro k hk Z hz; obtain ⟨j,hj,e⟩ := m k hk; rw [e]; exact move j hj _ hz)
    (by
      intro s n p Z l
      apply join (f '' s) (n.image _) (Set.forall_mem_image.mpr p)
      refine ⟨?_,?_⟩
      · rintro _ ⟨_,h,rfl⟩
        exact (f.le_iff ..).mpr (l.1 h)
      · intro W h
        apply (f⁻¹.le_iff ..).mp
        rw [f.inv_apply_apply]
        refine l.2 (fun U hu => (f.le_iff ..).mp ?_)
        rw [f.apply_inv_apply]
        exact h ⟨_,hu,rfl⟩) hx

namespace Responsive

variable (h : Responsive g S L X)
include h

theorem image (f : V.Aut) (m : ∀ k ∈ S, ∃ j ∈ S, ∀ Z, f⁻¹ (k Z) = j (f⁻¹ Z))
    (e : ∀ Y, M (f Y) = L Y) : Responsive g S M (f X) where
  mod := by rw [e]; exact h.mod
  slope := by
    obtain ⟨_,a,b,c⟩ := h.slope
    refine ⟨_,a,b,fun Y => ?_⟩
    rw [← f.apply_inv_apply Y,e,e,f.d]
    exact c _
  rise := by
    intro Y r
    have t := r.image _ m
    rw [f.inv_apply_apply] at t
    rw [← f.apply_inv_apply Y,e,e]
    exact h.rise t

theorem onFits (x : X.Fits g)
    (e : ∀ Y : V.Pt, Y.Fits g → M Y =ₐ[g.v] L Y) :
    Responsive g S M X where
  mod := by rtrop [h.mod,e X x]
  slope := by
    obtain ⟨b,m,u⟩ := x
    obtain ⟨c,p,k,l⟩ := h.slope
    refine ⟨_,p,k,fun Y => ?_⟩
    have t := X.d_clip Y b
    rw [u.clip] at t
    xrtrop only [p,e X (u.fits m),M.clip Y b,l (Y.clip b),t,e _ (Y.fits_clip m)]
  rise r := (e _ (r.fits x)).trans ((h.rise r).trans (e X x).symm)

theorem add (k : Responsive g S M X) : Responsive g S (L + M) X where
  mod := by rw [add_apply]; rtrop [h.mod,k.mod]
  slope := by
    obtain ⟨a,p,m,b⟩ := h.slope
    obtain ⟨c,q,n,d⟩ := k.slope
    refine ⟨a+c,add_nonneg p q,by rtrop,fun Y => ?_⟩
    rw [add_apply,add_apply]
    xrtrop only [b Y,d Y]
  rise r := by rw [add_apply,add_apply]; rtrop [h.rise r,k.rise r]

theorem smul {a : G.R} (m : g.Mod a.val) : Responsive g S (a • L) X where
  mod := by rw [smul_apply]; rtrop [h.mod]
  slope := by
    obtain ⟨c,p,k,d⟩ := h.slope
    refine ⟨max a 0 * c,by rtrop,by rtrop,fun Y => ?_⟩
    rw [smul_apply,smul_apply]
    xrtrop only [m,d Y]
  rise r := by rw [smul_apply,smul_apply]; xrtrop [h.rise r]

end Responsive

end OAI.NumberTheory.RankCircuits.Arena.Loss
