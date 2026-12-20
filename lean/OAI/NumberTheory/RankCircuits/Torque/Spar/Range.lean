/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Hose

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Tack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


lemma limited {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {S : NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
    {b : Board S V} {X Y : V.Flag} {u v : S → V.Flag}
    (f : Ramp b X u) (g : Ramp b Y v)
    (h : ∀ i, (u i).nd (v i) ≼ 1) :
    X.nd Y ≼ 1 := by
  by_contra hu
  let P := HDist.unif S
  let F := fun i => (u i).unitPt.d (v i).unitPt ^2
  have aux (u v : S → V.unitView.Pt) (a : Legal u) (b : Legal v) :
      Legal (fun i => (u i).d (v i) ^2) := by legal
  have l : Legal F := aux _ _ f.reg g.reg
  have a : rexpect P F ≤ X.nd Y ^2/2 := by
    rw [← rexpect_const P (X.nd Y ^2/2)]
    apply reval_mono _ l
    · legal
    · intro i; unfold F; xtrop only [hu,h i]
  have e := f.parcel.d_sq g.parcel
  xtrop +zetaDelta only [a,e,hu]


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}


lemma as_orbit (F : Cab z) (n : NS q) {u : ℝˢ} (b : u ≼ hsqrt s.a) :
    ∃ p, NS p ∧ F.move s u q = F.orbit s p := by
  let p := q.shear (u / hsqrt s.a - q.θ)
  have t : p.θ = u / hsqrt s.a := by
    unfold p
    standardize
    simp [Param.shear]
  refine ⟨p, HParam.ns_iff.mpr ?_, ?_⟩

  · have e : p.h = q.h ∧ p.v = q.v ∧ p.c = q.c := by unfold p; standardize; exact ⟨rfl,rfl,rfl⟩
    xtrop only [b,e,t,HParam.ns_iff.mp n]
  · rw [Cab.orbit,t,div_mul_cancel₀ _ (by xtrop only), Cab.move,Cab.move]
    unfold p; rw [Cab.lamp_shear]


lemma scalar_bound (pas : F.PAS) (g : s.Good gS) (e : s.ell ≺ 1)
    {q' : HParam} (n : NS q) (n' : NS q') {u v : ℝˢ}
    (b : u ≼ hsqrt s.a) (c : v ≼ hsqrt s.a) :
    (F.move s u q).nd (F.move s v q') ≼ 1 := by
  obtain ⟨p,np,h⟩ := as_orbit F n b
  obtain ⟨p',np',h'⟩ := as_orbit F n' c
  rw [h,h']
  have a := pas.upper g e np np'
  have t : HParam.ρ (std z.rankR) p p' ≼ 1 := by
    rw [HParam.ρ]; xtrop only [HParam.dsq_bdd (r:=std z.rankR) (by xtrop) np np']
  xrtrop only [a,t]

lemma tack_bound (pas : F.PAS) (e : s.ell ≺ 1)
    {q' : HParam} (n : NS q) (n' : NS q')
    (b : Breeze F s x) (c : Breeze F s y) (k) :
    (tack F s q k x).nd (tack F s q' k y) ≼ 1 := by
  rw [tack,tack,nd_act]
  have o := margin_orth F.air.home Classical.ofNonempty
  apply limited (puff_ramp b n o) (puff_ramp c n' o)
  intro i
  rw [b.free.margin_at,c.free.margin_at]
  exact scalar_bound pas b.good e n n' (b.small _) (c.small _)
