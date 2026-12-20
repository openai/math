/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Concert
public import OAI.NumberTheory.RankCircuits.Por.Stride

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

def face (_S : Stage F ξ ε r) (c : Slot) := c.t*r.p.log/c.b

lemma face_size (ha : r.Tag ε i a) : Size (S.face a) ε := by
  unfold face; trop [S.sector ha,r.log]

lemma face_gap (ha : r.Tag ε i a) :
    S.face a ≤ S.thick a ∧ S.thick a ≤ S.face a + r.p.log*a.nu := by
  have n : S.thick a = a.nu / (a.ell / r.p.log) := by rw [ha.ell]; rfl
  have g (y) : (a.mu/y) / (a.ell / r.p.log) = a.t*r.p.log/y := by
    unfold Slot.mu
    field_simp [a.ell_pos.ne',r.log.1.ne']
  have k := div_pos a.ell_pos r.log.1
  rw [n,face,← g]
  refine ⟨div_le_div_of_nonneg_right a.nu_bounds.1 k.le,
    (div_le_div_of_nonneg_right a.nu_bounds.2 k.le).trans ?_⟩
  rw [g,g]
  apply le_of_eq
  unfold Slot.nu; ring

lemma face_span (ha : r.Tag ε i a) (narrow : ξ ≺ 1) :
    span ε (S.face a) = span ε (S.thick a) := by
  have p := S.e.1
  have d := S.face_gap ha
  obtain ⟨l,u⟩ := d
  have l := div_le_div_of_nonneg_right l p.le
  have u := div_le_div_of_nonneg_right u p.le
  rw [add_div] at u
  apply (S.face_size ha).span.unique
  have t := (S.thick_size ha).span
  have k : r.p.log*a.nu / ε ≺ 1 := by trop only [narrow,S.sector ha,r.log]
  trop only [t,l,u,k]


namespace Concert
variable {S} (q : S.Concert)
include q

lemma bar_price (ha : r.Tag ε i a) (H : Size h ε) (f) :
    (S.bar ha H).price f = span ε (a.t*r.p.log) * (span ε h * S.hall.mean f) := by
  rw [Body.price,S.bar_mass,mul_assoc,Body.mean,q.bar_law]; rfl

lemma crawl {c} (hc : r.Tag ε j c) (ij : i < j)
    {δ} (E : Size δ ε) (small : δ < c.t)
    (D : Size ((c.t - δ)*r.p.log/c.b) ε)
    {f} (p : PL f) (nn : 0 ≤ f)
    (ha : r.Tag ε i a) :
    (span ε (a.t*r.p.log) - span ε (δ*r.p.log)) *
      (span ε ((c.t - δ)*r.p.log/c.b) * S.hall.mean f) ≤
        (S.lens ha hc ij).price f := by
  have v : Size (δ*r.p.log) ε := by trop [r.log]
  obtain ⟨k,l⟩ := exists_nat_gt (span ε (a.t*r.p.log) / span ε (δ*r.p.log))
  rw [div_lt_iff₀ (v.span_pos S.e.1)] at l
  induction k generalizing a with
  | zero =>
    push_cast at l
    exfalso; linarith [(S.width ha).span_pos S.e.1]
  | succ k ih =>
    by_cases le : span ε (a.t*r.p.log) ≤ span ε (δ*r.p.log)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
        (mul_nonneg (D.span_pos S.e.1).le (Body.mean_nn _ nn))).trans (Body.price_nn _ nn)


    have g := (S.width ha).minus v S.e.1 (not_le.mp le)
    rw [← sub_mul] at g
    obtain ⟨b,hb,t⟩ := S.zone.slot i (show Size (a.t - δ) ε by trop only [g,r.log])
    have ba := hb.le ha (by rw [t]; linarith [E.1])
    have e := (S.width hb).span_add v
    rw [← add_mul,t,sub_add_cancel,← t] at e
    push_cast at l
    have j := ih hb (by linarith only [l,e])
    have p := S.stride hb ha hc ij ba (fun _ => q.bar ha _)
      (by linarith) D (by rw [t,sub_sub_cancel]) p nn
    rw [q.bar_price, q.bar_price] at p
    linarith only [p,j]


open Filter
open scoped Topology

lemma lens_law (narrow : ξ ≺ 1) (ha : r.Tag ε i a) (hb : r.Tag ε j b) (ij : i < j) :
    (S.lens ha hb ij).law = S.hall.law := by
  symm
  refine Body.same_law _ _ q.hall (q.lens ha hb ij) (fun f p n => ?_)
  apply le_of_mul_le_mul_left _ (S.lens ha hb ij).mass_pos
  change _ ≤ (S.lens ha hb ij).price f
  rw [S.lens_mass,← S.face_span hb narrow,mul_assoc]
  let W := span ε (a.t*r.p.log)
  let V := span ε (b.t*r.p.log)
  let t := span ε (S.face b)
  change W * (t * _) ≤ _
  have k : Continuous (fun y => (W - V*y) * ((t*(1-y)) * S.hall.mean f)) := by fun_prop
  rw [show W = W - V * 0 by ring, show t = t*(1-0) by ring]
  apply le_of_tendsto (k.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with y (hy : 0 < y) (hy' : y < 1)
  have p₀ : 0 < std y := by standardize; exact hy
  have p₁ : std y < 1 := by standardize; exact hy'
  have p₂ : 0 < std (1-y) := by standardize; linarith
  have step : (b.t - b.t * std y)*r.p.log/b.b = S.face b * std (1-y) := by
    rw [show std (1-y) = 1 - std y by standardize; rfl]
    unfold face; ring
  have l := q.crawl hb ij (show Size (b.t * std y) ε by trop only [hb,p₀])
    (by simpa using mul_lt_mul_of_pos_left p₁ b.t_pos)
    (by rw [step]; trop only [S.face_size hb,p₂]) p n ha
  rw [step,mul_right_comm b.t, span_mul (S.width hb) (show HasSt (std y) y by trop),
      span_mul (S.face_size hb) (show HasSt (std (1-y)) (1-y) by trop)] at l
  exact l
