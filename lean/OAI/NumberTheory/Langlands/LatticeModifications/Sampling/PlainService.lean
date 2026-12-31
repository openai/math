module

import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Booth.Delegates.Delegate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy.WavyAction
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Arc.Through.Unfurl
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.ShortReady

/-! # Ordinary from general service -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

variable [MotionAPI] [ReadingAPI] [HarborAPI]
variable {R : Roster} {S : Shape R} {O : Layer S}
variable {Y : Deck O Empty} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {ct : Y.Activation r C} {crest : Y.Crest ct} (h : Total crest)

include h in
lemma plain_wind {p : ℝ} (hp : 0 < p) {w u} (hu : C.Wavy p w u)
    (s : Y.special.gd.Pixel) :
    (World.plain C).Wind crest s w u where
  bound := hu.bound
  flat := by
    intro A _ _ _ _ _ _ d a v g tst i m
    have : g = a.strings := funext tst.has
    subst g
    exact (hu.rotate i).flat_curve hp.le tst.curve a m
  sweep := by
    intro K T b _ j
    refine (((j.short_harbor ct hp).and (h j)).and
      Deck.Chart.OnShort.conditions).mono ?_
    rintro U δ a ⟨⟨⟨N,hN⟩,ht⟩,_,_,cv⟩ d hd z x ⟨f,_,hx,hf⟩ i
    refine ⟨a.path.strings,fun y => ?_,hf.strings.trans (Eq.symm hx),
      (hu.rotate i).curve cv hN⟩
    obtain ⟨f,hf,e⟩ := ht hd y
    exact ⟨f,0,e.symm,hf⟩

include h in
lemma plain_bid {vertical s Z L d m v}
    (hv : Offer ct vertical s Z L d m v) :
    (World.plain C).Bid crest s vertical Z L d m v := by
  obtain ⟨w,α,V,u,cred,⟨p,hp,hu⟩,weak,eq⟩ := hv.via
  have surj (x : C.Strings) : ∃ f : C.Framed, x = f.strings := by
    choose f hf using fun i => Tags.Framed.string_surjective (x i)
    exact ⟨f,(funext hf).symm⟩
  refine ⟨⟨hv.below,?_,?_,?_⟩,w,α,V,u,cred,plain_wind h hp hu s,weak,?_⟩
  · intro x
    obtain ⟨f,rfl⟩ := surj x
    rw [eq]
    apply clip_le
    obtain ⟨c,hc⟩ := hu.bound
    have b : (↑(c + V d f 0) : EReal) ≤ u f.strings + ↑(V d f 0) := by
      rw [EReal.coe_add]; gcongr; exact hc _
    exact ((EReal.bot_lt_coe _).trans_le b).ne'
  · intro x _
    obtain ⟨f,rfl⟩ := surj x
    exact ⟨f,0,rfl⟩
  · rintro _ f y rfl
    rw [Subsingleton.elim y 0]
    exact hv.located f
  · rintro _ f y rfl
    rw [Subsingleton.elim y 0]
    exact eq f

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

lemma plain_service (law : License R) [Licensed R law]
    (polars : ∀ {S : Shape R} {F : FieldOver R.toGround}
        (C : Scene S F), (World.plain C).WithPolars) :
    Service R law.skill where
  fair ct vertical s Z L emp high valid sel close tiled pos d hd := by
    obtain ⟨crest,P,cert,total,hc⟩ := emp
    refine Booth.Delegates.fair ?_ (Licensed.fair crest P vertical s Z L cert high valid sel close
      (fun _ _ i => i.elim) tiled pos _ World.plain_valid hc (polars _) d (by simp [hd]))
    exact ⟨rfl,id,plain_bid total⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
