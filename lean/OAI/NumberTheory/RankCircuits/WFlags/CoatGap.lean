/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Passage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096


namespace SQ
open Square Square.Curve

namespace Correction.Label
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X : C.Obj} {X' : HPrime → H.Obj} (a : q.Label W X X')
variable [W.Sound] [C.Compact]
open Bundle

/-- At any scale at which the correction has moderate volume gap, it has
moderate degree gap on all subobjects (without any affordability condition). -/
lemma mod_gap_of_vol {g : Scale}
    (v : g.Mod (a.raw.vol - a.out.vol : G.R)) (U) :
    g.Mod (a.raw.d U - a.out.d U : G.R) := by
  have bot := a.volume
  have m (V) : g.Mod (a.raw.mark V - a.out.mark V : G.R) := by
    rw [mark_out,mark]
    rtrop only [t.gaps,v,bot,a.cost_nonneg V,
      a.cost_cont (V:=V) (U:=⊤) (by simp; rtrop)]
  have k (U) : g.Mod (a.raw.clip U t.fast - a.out.clip U q.roof.fast : G.R) := by
    obtain ⟨V,hv⟩ := a.raw.best U t.fast
    obtain ⟨Y,hy⟩ := a.out.best U q.roof.fast
    have vy := hy.clip
    have vv := a.out.le_clip U V q.roof.fast
    rw [show q.roof.fast.rate = t.fast.rate from rfl] at vy vv
    rtrop -triggers only [t.gaps,hv.clip,vy,a.raw.le_clip U Y t.fast,vv,m V,m Y]
  unfold d
  rtrop only [t.gaps,k U,k ⊥]

end Correction.Label

namespace Setup
variable {z : Station} (k : Setup z) {s : Slot} {x : ℝˢ}
variable (hs : s.Good k.f) (hx : k.f.Mod x)
include hs hx

lemma gap_volume_coat : k.W.Mod (z.slot s x k.coat).vol := by
  let w := z.fare k.p₀ (- (k.offset : ℤˢ))
  have e := z.fare_neg_exp k.p₀ k.offset
  have mw : k.W.Mod w := by unfold w; trop
  have m : z.u.Mod (x-w) := by trop
  have h := z.twist_vol (s:=s) (by trop) k.has₀ m k.worn_base
    (e:=-(k.offset : ℤˢ)) (by trop)
  rw [sub_add_cancel] at h
  change _ =ₐ[_] ((z.slot s x k.coat).vol : ℝˢ) at h
  rtrop [k.base_vol_lower (s:=s) (by trop) m,k.base_vol_upper (s:=s) (by trop) m]

lemma gap_coat (U) :
    k.W.Mod ((z.slot s x k.base).d U - (z.slot s x k.coat).d U : z.G.R) := by
  let a := z.slot s x k.base
  let b := z.slot s x k.coat
  have p : (a.pole b (Hom.id _) : ℝˢ) =ₐ[z.r.v] 0 := by
    exact (z.slot_shrink (by trop) x k.worn_base k.ready_coat.worn
      (k.base_under_pad s _)).pole_zero
  have l := a.grade b (Hom.id _) ⊤ U
  have u := a.grade b (Hom.id _) U ⊥
  rw [Hom.id_stop,Hom.id_pass] at u
  simp at l u
  unfold a b at l u p
  rtrop only [l,u,p,k.gap_volume_coat hs hx,k.mod_base_vol hs hx]


variable [Passage]

lemma gap_degree (U) :
    k.W.Mod ((k.body s x).d U - (z.slot s x k.base).d U : z.G.R) := by
  have v : k.W.Mod ((z.slot s x k.coat).vol - (k.body s x).vol : z.G.R) := by
    rtrop only [k.gap_volume_coat hs hx,k.body_vol hs hx,k.mod_base_vol hs hx]
  have g : k.W.Mod ((z.slot s x k.coat).d U - (k.body s x).d U : z.G.R) :=
    (k.label s x k.coat).mod_gap_of_vol v U
  rtrop only [g,k.gap_coat hs hx U]

end Setup
end SQ
end OAI.NumberTheory.RankCircuits
