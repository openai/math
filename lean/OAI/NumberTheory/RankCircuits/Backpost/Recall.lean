/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

private theorem agree_leak {G : Scale} {κC : HX.Sig G} {C : HX G κC} {W X Y : C.Obj}
    (f g : X ⟶ₕ Y) {k : W ⟶ₕ X} (h : k.Injective) (e : f.comp k = g.comp k)
    (u : X.Sub) :
    (f.image u).leak (g.image u) ≤ X.dim - W.dim := by
  have i : k.image (k.preimage u) ≤ u := by rw [k.image_preimage]; exact inf_le_right
  refine (Sub.leak_anti_right _ (g.image_mono i)).trans ?_
  rw [← Hom.image_comp, ← e,f.image_comp]
  refine (f.leak_image_le ..).trans ?_
  rw [k.image_preimage,Sub.leak_inf,Sub.leak_eq (u ⊓ _)]
  simp
  rw [← show k.range.dim = W.dim from h.rank,← Sub.top_leak]
  exact Sub.leak_mono_left le_top _

variable (z : Station)
variable {s t : Slot} (hs : z.Live s) (ht : z.Live t)
include hs ht

/-- In recalling A through evaluation, lose ≤ the required trim width for
common denominator clearance (precompose both maps with a scaled inclusion). -/
theorem recall (A) (p : z.price A + 1/z.n ≤ s.mu) (u : (z.X s).Sub) :
    let k := z.ev t s.mu
    ((k.comp (z.ver s A)).image u).leak (((z.ver t A).comp k).image u) ≤
      z.G.res (z.price A + 1/z.n) := by
  obtain ⟨d,hd,dk,ok,dh,h⟩ := z.clear A
  let x := s.mu - (z.price A + 1/z.n)
  have hx : z.Width x := by unfold x; trop
  have pd : z.Pass x s.mu (z.scalar d) :=
    ⟨hx,hs.mu,z.ok_scalar dk,by unfold x; rw [z.ht_scalar_eq]; trop⟩
  have pn : z.Pass x s.mu (A * z.scalar d) := by
    rw [z.matrix_mul_scalar]
    exact ⟨hx,hs.mu,ok,by unfold x; trop⟩
  have a : z.Cheap A := by trop
  have e : (z.ver s A).comp (z.vx x s.mu (z.scalar d)) = z.vx x s.mu (A * z.scalar d) := by
    have i := z.ev_vx hs pd
    have j := z.ev_vx hs pn
    rw [z.ev_self hs,Hom.id_comp] at i j
    rw [i,j,z.ver_mul hs a pd.cheap,Hom.comp_assoc]
  have inj : (z.vx x s.mu (z.scalar d)).Injective := by
    rw [← Hom.id_comp (z.vx ..), ← z.ev_self hs, z.ev_vx hs pd]
    exact (z.ver_full hs pd.cheap (z.full_scalar hd)).1.comp (z.ev_inj_small hs hx (by unfold x; trop))
  refine (agree_leak _ _ inj ?_ u).trans ?_
  · rw [Hom.comp_assoc,e,z.ev_vx ht pn,z.ver_mul ht a pd.cheap,Hom.comp_assoc,
      Hom.comp_assoc,z.ev_vx ht pd]
  · rw [z.dim_X hs,z.dim_V hx]
    unfold x
    rw [Scale.res_sub (by trop) (by trop),sub_sub_cancel]

end OAI.NumberTheory.RankCircuits.Square.Station
