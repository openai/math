/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Parcel
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Stripe

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false



namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {z : G.R}
variable {S T : Obj.{0}} [HIdx S] [HIdx T]

lemma tones_mono (f : Paint S) (g : Paint T)
    (sub : ∀ i, ∃ j, f i = g j) : tones f ≤ tones g := by
  standardize with sub
  gcongr
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,h⟩ := sub i
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩

lemma Printable.mono {f : Paint S} (h : Printable G f) (g : Paint T)
    (sub : ∀ i, ∃ j, g i = f j) : Printable G g := by
  refine ⟨(tones_mono _ _ sub).trans h.1, fun i => ?_⟩
  obtain ⟨j,e⟩ := sub i
  rw [e]; exact h.2 _

lemma Printable.comp {f : Paint S} (h : Printable G f) (d : T ⟶ᵢ S) :
    Printable G (icomp f d) := h.mono _ fun i => ⟨d i,by rw [icomp_apply]⟩


variable [Nonempty S]
variable {b : Board S V}

namespace Stacks

variable (st : Stacks z b)
include st

lemma stripe {f : Paint T} (h : Printable G f)
    {r : ℝˢ} (bd : ∀ i, |f i| ≤ r)
    (m : G.Mod r) (mz : G.res r ≼ₐ[z] 1) :
    Packed z b (fun d => (b.stripe (icomp f d)).unitPt) where
  toStacks := st
  reg := by legal
  bound d := ⟨_,mz, ((st.covers.stripe (h.comp d)).box st.covers
    (fun _ => by rw [icomp_apply]; exact bd _)).unitPt m⟩
  follows d e P a k := by
    unfold HX.Obj.Flag.unitPt
    rw [Arena.Obj.leak_project]
    have zero := HX.Obj.Flag.leak_eq_zero _ _ _
      ((st.covers.stripe (h.comp d)).image st.covers
        (st.covers.stripe (h.comp e)) (by trop only [a]) (k.map f))
    rw [zero]
    simp
    trop

lemma parcel_stripe {f : Paint S} (h : Printable G f)
    {r : ℝˢ} (bd : ∀ i, |f i| ≤ r)
    (m : G.Mod r) (mz : G.res r ≼ₐ[z] 1) :
    Parcel z b (b.stripe f).unitPt (fun i => V.unitView.const (G.res (f i))) := by
  refine ⟨_,st.stripe h bd m mz,?_,?_⟩
  · rw [show icomp f (iid S) = f by standardize; rfl]

  · funext i
    have mi : G.Mod (f i) := by trop [bd i]
    rw [←HX.Obj.Flag.unitPt_const mi]
    refine congrArg HX.Obj.Flag.unitPt ((st.covers.stripe (h.comp (iconst S i))).eq ?_).symm
    rw [show icomp f (iconst S i) = iconst S (f i) by standardize; rfl]
    exact st.covers.stripe_const


lemma focus (x : HP S T) : Stacks z (b.focus x) :=
  ⟨st.log.focus x, (st.covers.focus x).slim⟩

lemma parcel_mix (x : HP S T) {f : Paint T} (h : Printable G f)
    {r : ℝˢ} (bd : ∀ i, |f i| ≤ r)
    (m : G.Mod r) (mz : G.res r ≼ₐ[z] 1) :
    Parcel z (b.focus x) (b.stripe (icomp f (hpGet x))).unitPt
      (fun i => V.unitView.const (G.res (f i))) := by
  have := hp_nonempty x
  have e := (st.covers.stripe (h.comp (hpGet x))).eq
    ((Board.striped_focus x f _).mp ((st.focus x).covers.stripe h))
  rw [e]
  exact (st.focus x).parcel_stripe h bd m mz

end Stacks
end OAI.NumberTheory.RankCircuits.Pas
