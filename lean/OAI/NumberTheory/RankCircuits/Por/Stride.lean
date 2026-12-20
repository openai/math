/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Joint
public import OAI.NumberTheory.RankCircuits.Por.Corner

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

omit [PlaceAPI] in
/-- Lift in the kernel of a map between bars. -/
lemma bar_kernel {G : Scale} {κC : HX.Sig G} {C : HX G κC} [C.Rolls] {X Y : C.Obj}
    {f : X ⟶ₕ Y} (p : f.Surjective) {d s} {x : (X.bar d).El s} (h : x ∈ₕ (f.bar d).ker) :
    ∃ y, y ∈ₕ f.ker ∧ X.toBar d y = x := by
  obtain ⟨x,rfl⟩ := X.toBar_surjective d x
  rw [Hom.mem_ker,Hom.bar_toBar,← Hom.mem_ker,toBar_ker] at h
  rw [← Sub.roll_top,← p.range,← Hom.image_rollIm] at h
  obtain ⟨y,k,e⟩ := Hom.mem_image.mp h
  rw [← toBar_ker,Hom.mem_ker] at k
  exact ⟨x-y,by rw [Hom.mem_ker,f.apply_sub,e,sub_self],by rw [Hom.apply_sub,k,sub_zero]⟩

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

variable {c : Slot}
  (ha : r.Tag ε i a) (hb : r.Tag ε i b) (hc : r.Tag ε j c)
  (ij : i < j) (ab : a ≤ b)
  (H : Size h ε)
  {l : r.tube z.main b h ⟶ₕ z.main.Lens b c r.p}
  (desc : l.comp (r.into z.main b h) = z.main.lo b c r.p)

include S ha hb hc ij ab desc

local notation "rez" => z.main.resY b a r.p Mode.canon
local notation "nxt" => z.main.focus b c a c r.p


lemma next_kernel :
    ((rez).bar (z.main.G.res h)).ker ≤ ((nxt).comp l).ker := by
  intro s x hx
  obtain ⟨y,m,rfl⟩ := bar_kernel
    (z.main.resY_surj_canon (S.live hb) ab S.has) hx
  rw [Hom.mem_ker,Hom.comp_apply,← l.comp_apply,desc,← Hom.comp_apply,
    (z.main.focus_comm (S.pairing hb hc ij) ab le_rfl (S.pairing ha hc ij)).1,
    Hom.comp_apply,Hom.mem_ker.mp m,Hom.apply_zero]

lemma stride_small {d} (step : d = (c.t - (b.t-a.t))*r.p.log / c.b) :
    l.ker ⊓ ((rez).bar (z.main.G.res h)).ker ≤
      (r.tube z.main b h).rollIm (z.main.G.res d) := by
  intro s x hx
  obtain ⟨m,k⟩ := Sub.mem_inf.mp hx
  obtain ⟨y,g,rfl⟩ := bar_kernel
    (z.main.resY_surj_canon (S.live hb) ab S.has) k
  rw [Hom.mem_ker,← l.comp_apply,desc,← Hom.mem_ker] at m
  rw [step]
  exact Hom.apply_mem_rollIm _
    (z.main.lo_ker_layer (S.pairing hb hc ij) ab (ha.same hb) (Sub.mem_inf.mpr ⟨m,g⟩))


lemma stride_diamond (small : b.t < a.t + c.t) (t) :
    l.image ((S.bar hb H).base.cut t) ⊓ (nxt).ker ⊆ₐ[gS]
      l.image ((S.bar hb H).base.cut t ⊓ ((rez).bar (z.main.G.res h)).ker) := by
  intro x m
  obtain ⟨i,k⟩ := Sub.mem_inf.mp m
  have low := (S.lo hb hc ij H l desc).cut S.board.o t
  have high := (S.hi_wire hb hc ij).cut t
  obtain ⟨y,v,rfl⟩ := Hom.mem_image.mp (high.2 (low.1 i))
  rw [Hom.mem_ker,← Hom.comp_apply,
    (z.main.focus_comm (S.pairing hb hc ij) ab le_rfl (S.pairing ha hc ij)).2,
    z.main.resY_self (S.live hc) S.has z.main.valid_canon,Hom.comp_id] at k
  have W : Size (a.t*r.p.log + c.t*r.p.log) ε := by trop [r.log]
  obtain ⟨p,m,z₀,e⟩ := S.socket ha hc ij W rfl H t v k
  have f : b.t*r.p.log ≤ _ := (mul_lt_mul_of_pos_right small r.log.1).le
  rw [add_mul] at f
  have u := (S.regular W).width z
  refine Hom.mem_image.mpr ⟨_,Sub.mem_inf.mpr ⟨Hom.mem_preimage.mp
    (S.scan_pass hb W f H t m),?_⟩,?_⟩
  · rw [Hom.mem_ker,scan,Hom.comp_apply,Hom.bar_toBar,← (rez).comp_apply,
      z.main.resY_ey (S.live hb) ab S.has u,z₀,Hom.apply_zero]
  · rw [scan,Hom.comp_apply,← l.comp_apply,desc,← Hom.comp_apply,
      z.main.lo_ey (S.pairing hb hc ij) u,Hom.comp_apply,e]


omit desc

lemma stride
    (ready : ∀ {h} (H : Size h ε), (S.bar hb H).Ready)
    (small : b.t < a.t + c.t)
    {d} (D : Size d ε) (step : d = (c.t - (b.t-a.t))*r.p.log / c.b)
    {f} (p : PL f) (nn : 0 ≤ f) :
    (S.bar hb D).price f - (S.bar ha D).price f ≤
      (S.lens hb hc ij).price f - (S.lens ha hc ij).price f := by
  let t := S.kill b c
  have T := S.kill_size hb hc
  let h := d + t
  have H : Size h ε := by unfold h t; trop
  have eq : z.main.G.res h = z.main.G.res d + z.main.G.res t :=
    Scale.res_add (S.mod_size D) (S.mod_size T)
  have le : z.main.G.res d ≤ z.main.G.res h := by
    rw [eq]; exact le_add_of_nonneg_right (S.pos T).le
  have le' : z.main.G.res t ≤ z.main.G.res h := by
    rw [eq]; exact le_add_of_nonneg_left (S.pos D).le
  let l := (z.main.lo b c r.p).barDesc
    ((Obj.rollIm_anti _ le').trans (S.killed hb hc ij))
  have desc : l.comp (r.into z.main b h) = z.main.lo b c r.p := by
    ext; rw [Hom.comp_apply]; exact Hom.barDesc_toBar ..


  have thinner := S.bar_res hb ha ab H
  have e := (S.bar_split ha H D T le rfl).price (thinner.ready (ready H)) p
  rw [eq_sub_of_add_eq e.symm,sub_sub_eq_add_sub,add_sub_right_comm]
  refine increment (S.lo hb hc ij H l desc) (S.focus hb hc ij ha hc ab le_rfl)
    thinner (S.bar_cut hb H D le) (S.bar_cut ha H T le')
    (S.next_kernel ha hb hc ij ab desc)
    ?_ (S.stride_diamond ha hb hc ij ab H desc small) (z.main.G.res d)
    ?_ ?_ ?_ (ready H) p nn
  · rw [barCut_ker]
    exact S.stride_small ha hb hc ij ab desc step
  · rw [barCut_ker]
  · intro x
    rw [barCut_ker]
    exact ((S.bar_free hb H x).inf_rollIm (S.bar_block hb H).free _).le
  · rw [barCut_ker,(S.bar_block ha H).free.ker,show z.main.G.res h - z.main.G.res d =
      z.main.G.res t from sub_eq_iff_eq_add'.mpr eq]
