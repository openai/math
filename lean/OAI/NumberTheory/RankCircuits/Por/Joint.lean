/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Density
public import OAI.NumberTheory.RankCircuits.Por.Surcharge
public import OAI.NumberTheory.RankCircuits.HX.BarProduct
public import OAI.NumberTheory.RankCircuits.Echo.Diamond

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

abbrev scan (_S : Stage F ξ ε r) (a : Slot) (w d) :=
  (r.into z.main a d).comp (z.main.ey a r.p w)

lemma scan_pass (ha : r.Tag ε i a) (W : Size w ε) (l : a.t*r.p.log ≤ w)
    (H : Size h ε) (t) :
    VF.seen (z.main.G.res h) (S.reel w t) ⊆ₐ[gS]
      (S.scan a w h).preimage ((S.bar ha H).base.cut t) := by
  rw [← Hom.image_leAt,dead_image (S.bar_block ha H).free.kill]
  exact (S.ey_image ha _ W l H (S.bar_block ha H).free.kill t).1

variable (ha : r.Tag ε i a) (hb : r.Tag ε j b) (ij : i < j)
  (W : Size w ε) (width : w = a.t*r.p.log + b.t*r.p.log)
include ha hb ij W width

lemma joint {s} {x : (r.full z.main a).El s} {y : (r.full z.main b).El s}
    (match_ : z.main.lo a b r.p x = z.main.hi a b r.p y) :
    ∃ c, c ∈ₕ (S.film w).range ∧ z.main.ey a r.p w c = x ∧ z.main.ey b r.p w c = y := by
  rw [← S.arc_tag W ha]
  exact (Aperture.lens_match_iff (S.pairing ha hb ij) ((S.regular W).width z)
    (by rw [add_mul,width]) x y).mp match_


lemma suffix_range (d) :
    (r.tube z.main a d ×ₕ r.tube z.main b d).rollIm (z.main.G.res (S.kill a b)) ≤
      ((S.scan a w d).pair (S.scan b w d)).image (S.film w).range := by
  intro s c hc
  rw [mem_rollIm,El.exists_pair] at hc
  obtain ⟨x,y,rfl⟩ := hc
  obtain ⟨x,rfl⟩ := (S.inlet ha d).epi x
  obtain ⟨y,rfl⟩ := (S.inlet hb d).epi y
  have k (u : (z.main.Lens a b r.p).El s) : u.roll (z.main.G.res (S.kill a b)) = 0 := by
    rw [← Sub.mem_bot,← S.lens_dead ha hb ij]
    exact mem_rollIm.mpr ⟨_,rfl⟩
  rw [El.pair_roll,← Hom.apply_roll,← Hom.apply_roll]
  obtain ⟨c,m,h,i⟩ := S.joint ha hb ij W width (x := x.roll (z.main.G.res (S.kill a b)))
    (y := y.roll (z.main.G.res (S.kill a b))) (by rw [Hom.apply_roll,Hom.apply_roll,k,k])
  rw [← h,← i]
  refine Hom.mem_image.mpr ⟨_,m,?_⟩
  simp [scan]


lemma lift {d} (D : Size d ε) (H : Size h ε) (e : d = h + S.kill a b) (t) :
    (S.film w).range ⊓ ((S.scan a w d).pair (S.scan b w d)).preimage
        (((S.bar ha D).base.cut t).prod ((S.bar hb D).base.cut t))
    ⊆ₐ[gS] VF.seen (z.main.G.res h) (S.reel w t) := by
  have q := S.kill_size ha hb
  have eq : z.main.G.res d = z.main.G.res h + z.main.G.res (S.kill a b) := by
    rw [e,Scale.res_add (S.mod_size H) (S.mod_size q)]
  have rate : S.rate (a.t*r.p.log) + S.rate (b.t*r.p.log) = S.rate w := by
    rw [width,S.rate_add (S.width ha) (S.width hb)]
  have bars := (S.bar_block ha D).free.prod (S.bar_block hb D).free
  rw [rate] at bars
  have v := (S.bar_free ha D t).prod (S.bar_free hb D t)
  have rg := S.suffix_range ha hb ij W width d
  refine (surcharge S.board (z.main.free_Vy S.has ((S.regular W).width z)) (S.range_free W)
    bars v (S.pos H).le (S.below H) (by rw [eq]; exact le_add_of_nonneg_right (S.pos q).le)
    (by simpa only [show z.main.G.res d - z.main.G.res h = _ from (sub_eq_iff_eq_add'.mpr eq)]
      using rg)
    (.of_le ((S.film w).image_le_range (S.reel w t))) ?_ ?_).trans
    (eye_from (S.reel_arc W H t).2 (.of_le le_sup_right))


  · refine (S.reel_arc W D t).2.trans ?_
    intro x hx
    simpa using And.intro (S.scan_pass ha W (by trop) D t hx) (S.scan_pass hb W (by trop) D t hx)
  · have de := (S.density_slot ha t).add (S.density_slot hb t)
    rw [← add_mul,rate] at de
    refine ((de.mul_left ?_).trans (S.reel_arc W H t).1.symm).le
    rtrop only [S.e,H]


lemma socket (H : Size h ε) (t)
    {y : (r.full z.main b).El (gS.eye z.main.G)}
    (hy : y ∈ₕ (S.root hb).flag.cut t)
    (zero : z.main.hi a b r.p y = 0) :
    ∃ c, c ∈ₕ VF.seen (z.main.G.res h) (S.reel w t) ∧
      z.main.ey a r.p w c = 0 ∧ z.main.ey b r.p w c = y := by
  obtain ⟨c,m,e,g⟩ := S.joint ha hb ij W width (x := 0) ((Hom.apply_zero _).trans zero.symm)
  let d := h + S.kill a b
  have D : Size d ε := by unfold d; trop [S.kill_size ha hb]
  refine ⟨c,S.lift ha hb ij W width D H rfl t (Sub.mem_inf.mpr ⟨m,?_⟩),e,g⟩
  simp [scan,e,g]
  exact Hom.mem_image.mpr ⟨_,hy,rfl⟩
