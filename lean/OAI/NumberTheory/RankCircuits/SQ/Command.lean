/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Portrait
public import OAI.NumberTheory.RankCircuits.SQ.VerBill
public import OAI.NumberTheory.RankCircuits.Lens.StableScalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z) {s : Slot}

variable {A : z.mat} {u : k.space.Aut}

theorem sky_ver (ha : k.J.Mod (z.price A)) :
    k.sky.Budget k.J k.sky (z.ver k.B A) 0 := by
  refine ((z.slot_ver_price k.size_B (by change z.u.Mod k.len; trop)
    z.worn_canon (by trop)).coarsen (by trop)).relax ?_
  xtrop only [ha,k.tiny_B_nu]

theorem global_ver (ha : k.J.Mod (z.price A)) :
    k.globalSec.Budget k.J k.globalSec (z.ver k.B A) 0 := by
  simpa only [Hom.comp_id, Hom.id_comp, add_zero] using
    k.sky_globalSec.comp ((k.sky_ver ha).comp k.globalSec_sky)

theorem d_global_ver (ha : k.J.Mod (z.price A)) (hu : u.hom = z.ver k.B A) (X) :
    k.globalSec.d (u.image X) =ₐ[k.J.v] k.globalSec.d X := by
  have b := k.global_ver ha
  rw [← hu] at b
  xrtrop -triggers only [b.cost_aut X]

theorem fixed_ver_iff (ha : k.J.Mod (z.price A)) (hu : u.hom = z.ver k.B A) (X) :
    k.Fixed (u.image X) ↔ k.Fixed X := by
  have act := (z.action k.live_B).toVertAction
  have le : k.J ≤ z.d := by trop
  have cheap : z.Cheap A := by trop
  constructor
  · intro fixed
    have b := fixed.vert_preimage act le cheap
    rwa [← hu,Iso.preimage_image] at b
  · intro fixed
    rw [hu]
    exact fixed.vert_image act le cheap

theorem paid_ver_iff (hs : s.Good k.f) (ha : k.f.Mod (z.price A))
    {v : (z.X s).Aut} (hv : v.hom = z.ver s A) (U) :
    k.Paid s (v.image U) ↔ k.Paid s U := by
  have b := k.slot_ver_price (s := s) (by trop) z.u.mod_zero k.ready_coat
    (A := A) (by trop)
  change (k.body s 0).Budget z.u (k.body s 0) _ _ at b
  rw [← hv] at b
  xtrop only [hs,ha,b.cost_aut U]

theorem carries_sky (s) (ha : z.ReadyVer k.J A) :
    Correction.Carries k.sky (k.scope s) k.sky (k.scope s)
      (z.ver k.B A) (fun i => k.act s i A) where
  compat i := ⟨_,
    z.slot_spec_ver k.live_B (k.has i) _ _ (z.worn_canon _ (k.has i))
      (z.worn_canon _ (k.has i)) (by trop only [ha.mod]) (ha.ok.flies ..),
    k.act_hi s (ha.ok.integralAt _)⟩

theorem scan_ver (s) (ha : z.ReadyVer k.J A) (hu : u.hom = z.ver k.B A) (X) :
    k.J.Tiny ((k.scan s (u.image X)).delta ((k.command s A).image (k.scan s X))) := by
  rw [hu]
  unfold scan command
  xrtrop only [(k.carries_sky s ha).delta_image (k.sky_ver ha.mod)
    (hu ▸ u.bijective) (by trop) X]

theorem read_ver (hs : s.Good k.f) (ha : z.ReadyVer k.f A)
    {v : (z.X s).Aut} (hv : v.hom = z.ver s A) (U) :
    k.f.Mod ((k.read s (v.image U)).delta ((k.command s A).image (k.read s U))) := by
  have live : z.Live s := by trop
  have c := k.carries_ver live 0 0 k.ready_base k.ready_base
    (by trop only [ha.mod]) (fun p _ => ha.ok.flies ..)
  have b := z.slot_ver_ht (s := s) (by trop) z.u.mod_zero k.worn_base (ha.up (by trop))
  rw [hv,← k.read_slot live 0 k.ready_base, ← k.read_slot live 0 k.ready_base]
  unfold command
  xrtrop only [hs,ha.bound,c.delta_image b (hv ▸ v.bijective) (by trop only [hs,ha.bound]) U]

variable [Soundness] (hs : s.Good k.f)
include hs

theorem dim_command (ha : z.ReadyVer k.J A) (hu : u.hom = z.ver k.B A)
    (M : (k.screen s).Sub) :
    ((k.command s A).image M).dim =ₐ[k.J.v] M.dim := by
  have e := k.scan_ver s ha hu ⊤
  rw [Hom.image_top, Iso.range_eq, k.scan_top hs, Sub.delta_eq] at e
  simp only [top_sup_eq,top_inf_eq] at e
  generalize k.command s A = f at *
  xrtrop only [e,f.dim_inf_ker_add_image ⊤,f.dim_inf_ker_add_image M,
    Sub.dim_mono (inf_le_inf_right f.ker (show M ≤ ⊤ from le_top))]

theorem leak_command (ha : z.ReadyVer k.J A) (hu : u.hom = z.ver k.B A)
    (M N : (k.screen s).Sub) :
    ((k.command s A).image M).leak ((k.command s A).image N) =ₐ[k.J.v] M.leak N := by
  rw [Sub.leak_eq, ← Hom.image_sup, Sub.leak_eq]
  rtrop -triggers only [k.dim_command hs ha hu N, k.dim_command hs ha hu (M ⊔ N)]

theorem delta_command (ha : z.ReadyVer k.J A) (hu : u.hom = z.ver k.B A)
    (M N : (k.screen s).Sub) :
    ((k.command s A).image M).delta ((k.command s A).image N) =ₐ[k.J.v] M.delta N := by
  unfold Sub.delta
  rtrop -triggers only [k.leak_command hs ha hu M N,k.leak_command hs ha hu N M]

omit [Soundness] hs in
private theorem plugin {a b c d : (k.screen s).Sub}
    (p : k.f.Mod (a.delta b)) (q : k.f.Mod (c.delta d)) :
    k.f.Mod ((a.delta c).val - (b.delta d).val) := by
  xrtrop -triggers only [p,q,a.delta_triangle b c,b.delta_triangle d c,
    b.delta_triangle a d,a.delta_triangle c d,a.delta_comm b,c.delta_comm d]

variable {v : (z.X s).Aut}

/-- Even additively, pair gap only changes moderately. -/
theorem depiction_ver (ha : z.ReadyVer k.f A) (hu : u.hom = z.ver k.B A)
    (hv : v.hom = z.ver s A) (X U) :
    k.f.Mod (((k.scan s (u.image X)).delta (k.read s (v.image U))).val
      - ((k.scan s X).delta (k.read s U)).val) := by
  have a := ha.up (show k.f ≤ k.J by trop)
  have p : k.f.Mod ((k.scan s (u.image X)).delta ((k.command s A).image (k.scan s X))) := by
    xtrop only [k.scan_ver s a hu X]
  xtrop only [k.plugin p (k.read_ver hs ha hv U),k.delta_command hs a hu (k.scan s X) (k.read s U)]

/-- Vertical actions on portrayals (both directions). -/
theorem depicts_ver_iff (ha : k.f.Mod (z.price A))
    (hu : u.hom = z.ver k.B A) (hv : v.hom = z.ver s A) (X U) :
    k.Depicts s (u.image X) (v.image U) ↔ k.Depicts s X U := by
  have cu := k.fixed_ver_iff (by trop) hu X
  have cv := k.paid_ver_iff hs ha hv U
  obtain ⟨D,N,d,n,_,f⟩ := z.clear_ver ha (by trop)
  obtain ⟨b,hb,eb⟩ := f k.live_B
  obtain ⟨w,hw,ew⟩ := f (s := s) (by trop)
  rw [← hu] at eb
  rw [← hv] at ew
  have q := k.depiction_ver hs (u := b*u) (v := w*v) n eb ew X U
  rw [Iso.image_mul,Iso.image_mul] at q
  have p := k.depiction_ver hs d hb hw (u.image X) (v.image U)
  constructor
  · intro h
    refine ⟨cu.mp h.fixed,cv.mp h.paid,?_⟩
    change k.f.Tiny (_ / k.len)
    xtrop only [p,q,h.gap_len]
  · intro h
    refine ⟨cu.mpr h.fixed,cv.mpr h.paid,?_⟩
    change k.f.Tiny (_ / k.len)
    xtrop only [p,q,h.gap_len]

end OAI.NumberTheory.RankCircuits.SQ.Setup
