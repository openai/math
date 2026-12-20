/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Backpost

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC}

/-- An internal family of stamps whose copies of V cover W, with negligible waste. -/
structure Postage (V W : C.View g) (I : NSA.Obj.{0}) [G.Small I] where
  stamp : I → (V.carrier ⟶ₕ W.carrier)
  legal : Legal stamp
  surj : (Hom.copi stamp).Surjective
  v_unit : V.carrier.dim = V.unit
  w_unit : W.carrier.dim = W.unit
  tight : W.Tiny (G.res (hcard I) * V.unit - W.unit)

namespace Postage
variable {V W : C.View g} {I : NSA.Obj.{0}} [G.Small I] (p : Postage V W I)

abbrev sheet := Hom.copi p.stamp

theorem waste : W.Tiny p.sheet.ker.dim := by
  have h := p.sheet.dim_ker_add_range
  rw [Obj.dim_pi (fun _ : I => V.carrier), Scale.sum_const (I := I) V.carrier.dim,
    p.surj.range,Sub.dim_top,p.v_unit,p.w_unit] at h
  rw [eq_sub_of_add_eq h]
  exact p.tight

include p in
theorem weigh {x : G.R} (hx : V.Small x) :
    G.res (hcard I) * x / W.unit =ₐ[G.res g.v] x / V.unit := by
  have t := p.tight
  unfold Chart.Small Chart.rel at hx
  unfold Chart.Tiny Chart.rel at t
  rw [sub_div,div_self W.pos.ne'] at t
  rw [show G.res (hcard I) * x / W.unit =
    (G.res (hcard I) * V.unit / W.unit) * (x / V.unit) by field_simp [V.pos.ne']]
  unfold AlmostEq
  rw [← sub_one_mul]
  rtrop [V.pos,W.pos,V.le,p.tight]

def send : CutMap V.carrier W.carrier where
  toFun x := p.sheet.image (Sub.pi (fun _ => x))
  mono := fun _ _ h => p.sheet.image_mono (Sub.pi_mono (fun _ => h))
  bot := by simp
  top := by rw [Sub.pi_top]; exact p.surj.range
  legal := by legal

private theorem leak_le {X Y : C.Obj} (u v : X.Sub) (f : X ⟶ₕ Y) :
    u.leak v ≤ (f.image u).leak (f.image v) + f.ker.dim := by
  rw [f.leak_image,f.preimage_image]
  refine (u.leak_triangle (f.ker ⊔ v) v).trans (add_le_add le_rfl ?_)
  rw [Sub.sup_leak,v.leak_self,add_zero]
  exact f.ker.leak_le_dim _

theorem spread (x y : V.carrier.Sub) :
    (p.send x).leak (p.send y) / W.unit =ₐ[G.res g.v] x.leak y / V.unit := by
  let a := Sub.pi (fun _ : I => x)
  let b := Sub.pi (fun _ : I => y)
  have h : a.leak b = G.res (hcard I) * x.leak y :=
    (Sub.leak_pi (fun _ : I => x) (fun _ : I => y)).trans (Scale.sum_const (I := I) (x.leak y))
  have l : (p.send x).leak (p.send y) ≤ a.leak b := p.sheet.leak_image_le a b
  have r : a.leak b ≤ (p.send x).leak (p.send y) + p.sheet.ker.dim := leak_le a b p.sheet
  have e : W.Tiny (a.leak b - (p.send x).leak (p.send y)) := by rtrop [p.waste]
  unfold Chart.Tiny Chart.rel at e
  rw [sub_div,h] at e
  rtrop [p.weigh (V.small_sub_leak x y), V.le]

theorem iso : V.CutIsometry W p.send := by
  intro x y
  rtrop [p.spread x y,V.le,V.small_sub_leak x y,W.small_sub_leak (p.send x) (p.send y)]

/-- Arena embedding by postage. -/
def mail := p.iso.descends.map

theorem legal_mail : Legal p.mail := by unfold mail; legal

theorem embeds : Arena.Embeds p.mail :=
  p.iso.embeds p.iso.descends

theorem projects {X : V.carrier.Flag} {x : V.Pt} (hx : V.Projects X x) :
    W.Projects (p.send.map X) (p.mail x) :=
  hx.map p.iso.descends

variable [Nonempty I]

theorem sends {x : V.carrier.Sub} {y : W.carrier.Sub}
    (land : ∀ i, V.Tiny (((p.stamp i).image x).leak y)) :
    W.Tiny ((p.send x).leak y) := by
  let a i := (p.stamp i).image x
  have la : Legal a := by have : Legal p.stamp := p.legal; unfold a; legal
  have l : Legal (fun i => (a i).leak y) := by legal
  obtain ⟨j,m⟩ := l.exists_max
  let t := (a j).leak y
  have b : (p.send x).leak y ≤ G.res (hcard I) * t := by
    rw [← Scale.sum_const (I := I) t,
      show p.send x = ⋁ₕ i, a i from Hom.image_copi_pi (U := fun _ => x) (hf := p.legal)]
    exact (Sub.join_leak a y).trans (Scale.sum_mono (g := fun _ : I => t) l (by legal) m)
  have tt : V.Tiny t := land j
  have tw : W.Tiny (G.res (hcard I) * t) := by
    rtrop [p.weigh (show V.Small t by rtrop),V.le]
  rtrop [(p.send x).leak_nonneg y]

/-- Landing through *each* stamp detects the embedded image. -/
theorem matches_mail {X : V.carrier.Flag} {Y : W.carrier.Flag} {x : V.Pt} {y : W.Pt}
    (hx : V.Projects X x) (hy : W.Projects Y y)
    (land : ∀ t i, V.Tiny (((p.stamp i).image (X.cut t)).leak (Y.cut t)))
    (len : ∀ t, (X.cut t).dim / V.unit =ₐ[G.res g.v] (Y.cut t).dim / W.unit) :
    p.mail x = y := by
  refine ((p.projects hx).eq_iff hy).mpr ?_
  suffices (p.send.map X).d₁ Y / W.unit =ₐ[G.res g.v] 0 by rtrop [W.le]
  layer t
  rw [p.send.cut_map]
  obtain ⟨b,_,m,x₁,y₁⟩ := hx.fits.both hy.fits
  rcases le_or_gt t (-b) with h|h
  · simp [x₁.low h,y₁.low h,p.send.top]
  rcases lt_or_ge b t with k|k
  · simp [x₁.high k,y₁.high k,p.send.bot]
  right; refine ⟨?_,by rtrop [W.le]⟩
  let u := p.send (X.cut t)
  let v := Y.cut t
  change (u.leak v + v.leak u) / _ =ₐ[_] _
  have r := p.spread (X.cut t) ⊥
  rw [p.send.bot,Sub.leak_bot,Sub.leak_bot] at r
  change u.dim / _ =ₐ[_] _ at r
  have l : u.dim / W.unit =ₐ[G.res g.v] v.dim / W.unit := r.trans (len t)
  have tu : W.Tiny (u.leak v) := p.sends (land t)
  rw [show v.leak u = u.leak v + v.dim - u.dim from by
    unfold Sub.leak; rw [inf_comm]; ring, add_div, sub_div, add_div]
  rtrop [W.le]

omit [Nonempty I] in
theorem stamp_le_send (x : V.carrier.Sub) (i : I) :
    (p.stamp i).image x ≤ p.send x := by
  rw [show p.send x = ⋁ₕ j, (p.stamp j).image x from
    Hom.image_copi_pi (U := fun _ => x) (hf := p.legal)]
  exact Sub.le_join (fun j => (p.stamp j).image x) i

/-- It suffices to intertwine actions through each stamp. -/
theorem mail_act (a : V.carrier.Aut) (b : W.carrier.Aut)
    (h : ∀ i u, V.Tiny (((p.stamp i).image (a.image u)).leak
      (b.image ((p.stamp i).image u))))
    (x : V.Pt) :
    p.mail (V.act a x) = W.act b (p.mail x) := by
  obtain ⟨X,hx⟩ := x.lift_raw
  apply p.matches_mail (hx.act a) ((p.projects hx).act b)
  · intro t i
    rw [Iso.cut_move,Iso.cut_move,p.send.cut_map]
    let v := (p.stamp i).image (a.image (X.cut t))
    have l := Sub.leak_anti_right v (b.image_mono (p.stamp_le_send (X.cut t) i))
    rtrop +zetaDelta [h i (X.cut t),v.leak_nonneg (b.image (p.send (X.cut t)))]
  · intro t
    rw [Iso.cut_move,Iso.cut_move,p.send.cut_map,a.dim_image,b.dim_image]
    simpa only [p.send.bot,Sub.leak_bot] using (p.spread (X.cut t) ⊥).symm

end Postage
end OAI.NumberTheory.RankCircuits.Backpost

/- Rebuild. -/
