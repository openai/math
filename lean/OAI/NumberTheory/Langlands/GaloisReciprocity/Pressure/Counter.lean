module

import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Wave
public import OAI.NumberTheory.Langlands.MixedProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.PoleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Fulfills
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.GeoRay

/-!
# The wave machine at an arithmetic evaluation

One flowing block. Produce a kiosk wave from the arithmetic stream
and ticket beams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open ArithmeticIntersections Arith Mixed Annuli BLine Set

abbrev TiltK (p : Nat.Primes) := Tilt p (Cp p)

variable [LMS.RevalueAPI.{0}] [EvalRank] [EvalConvolution] [HaveCanSpec]
  {R : Arith} [R.Full] {v : R.Place}

/-- Mixed arena at one evaluation. -/
@[instance_reducible]
def field (e : v.Eval) (A B : Row R.B) (hm : B.dim = 1) : Arena where
  A := A.bdl.Cut
  B := B.bdl.Cut
  C := (A * B).bdl.Cut
  X := e.Total A
  Y := e.Total B
  Z := e.Total (A * B)
  ccX := BTMetric.rankCC _
  ccY := BTMetric.rankCC _
  ccZ := BTMetric.rankCC _
  I := Sb.pair ..
  H := v.canSpec.prismEval e A
  Q := v.canSpec.prismEval e B
  D := v.canSpec.prismEval e (A * B)
  P := e.system.product A B
  compatible := v.canSpec.compatible_prismEval e A B
  convolves := e.convolves A B
  unit := by rw [Sb.rk_top]; exact hm
  zeroX := by simp
  zeroY := by simp
  zeroZ := by simp



variable {p : Nat.Primes} {F : GField} {I H : Type}

/-- Data for making a kiosk. -/
structure Counter (p : Nat.Primes) (e : v.Eval) (A B : Row R.B)
    (F : GField) (I H : Type) where
  t : Ticket (TiltK p) I H
  put : H → e.Total B
  stream : Stream p v A.bdl
  u : ℝ
  σ : ℝ
  L : ℝ
  z : I → TiltK p
  δ : ℝ
  color : I → F.G
  ι : F →+* Cp p
  r : Request F
  q : Target F A.bdl
  ram : ℕ

variable {e : v.Eval} {A B : Row R.B}

namespace Counter

variable (c : Counter p e A B F I H) (hm : B.dim = 1)

def act (z : TiltK p) (t : ℝ) : e.Total A :=
  c.stream.display e A.dim_pos (cpTeich z) t

def kiosk : Kiosk (field e A B hm) (TiltK p) I H where
  t := c.t
  put := c.put
  act := c.act
  u := c.u
  σ := c.σ
  L := c.L
  z := c.z
  δ := c.δ

def spare := A.dim - c.u*c.L


structure Stock (rail : I → ℝ → A.bdl.Cut) (h T : ℝ) : Prop where
  u : 0 < c.u
  scale : 0 < c.σ
  width : 0 < c.L
  more : 3*T < c.L
  excess : c.spare ∈ Icc 0 (h*c.u)
  tol : 0 < h
  rate : c.r.rate p = c.σ * c.L
  at_loc : c.r.At c.ι c.ram
  ram : 0 < c.ram
  radius {z} : pt z ∈ c.t.market.dom → Depth p z (c.ram:ℝ)⁻¹
  hits (i : I) (d : ℚ) : c.r.Hits c.ι 0 (c.color i) (cpTeich (c.z i)) d
  level (i) (s : ℝ) : s ∈ Icc 0 1 → c.q.level 0 (c.color i) s = rail i (c.L * (1-s))
  fulfills : c.stream.Fulfills e c.ι c.r c.q
  ray (z) : pt z ∈ c.t.market.dom → IsGeoRay (c.act z)
  velocity (z) : pt z ∈ c.t.market.dom →
    displacement 0 (c.act z 1) = unitSlope c.spare (c.u*c.L) 0


variable {c} {rail : I → ℝ → A.bdl.Cut} {h T : ℝ}

section
omit [LMS.RevalueAPI] [EvalRank] [EvalConvolution] [HaveCanSpec]
private theorem norm_lt {n : ℕ} (hn : 0 < n) {z : TiltK p} (hz : Depth p z (n:ℝ)⁻¹) :
    ‖z‖ < 1 := by
  rw [hz.norm_eq, ← pRad_zero p, pRad_lt_pRad]; positivity

private theorem thick {n : ℕ} {z : TiltK p} (hz : Depth p z (n:ℝ)⁻¹) :
    Thick (n:ℚ)⁻¹ (cpTeich z) :=
  thick_cpTeich (by positivity) (by simpa using hz.norm_eq.le)

theorem isRoot {n : ℕ} (hn : 0 < n) {z : TiltK p} (hz : Depth p z (n:ℝ)⁻¹) :
    IsRoot (cpTeich z) :=
  ⟨_, by positivity, thick hz⟩

private theorem product (q : Poles (TiltK p)) (z : TiltK p) (hz : ∀ i, z ≠ q.center i) :
    ∏ i, dist z (q.center i) = pRad p (q.potential p z) ^ q.count := by
  have hp := Real.log_pos (show 1 < (p.val : ℝ) from by exact_mod_cast p.prop.one_lt)
  have hn : 0 < (q.count:ℝ) := by exact_mod_cast q.pos
  apply Real.log_injOn_pos (Finset.prod_pos fun i _ => dist_pos.mpr (hz i))
    (pow_pos (pRad_pos ..) _)
  rw [Real.log_prod (fun i _ => (dist_pos.mpr (hz i)).ne'), Real.log_pow, log_pRad,
    Poles.potential, Finset.sum_neg_distrib, ← Finset.sum_div]
  field_simp


end
theorem spare_wave : (c.kiosk hm).wave.spare = c.spare := by
  have h : BT.mass (e.Total A) = A.dim := by simp [Place.Eval.Total]
  exact congrArg (· - c.u*c.L) h

theorem Stock.active [Request.PoleAPI] (g : c.Stock rail h T) :
    (c.kiosk hm).wave.Active p h where
  positive := g.u
  scale := g.scale
  width := g.width
  tolerance := g.tol
  spare := by rw [spare_wave]; exact g.excess.1
  small := by rw [spare_wave]; exact g.excess.2
  ray := g.ray
  zero z _ := c.stream.display_zero ..
  velocity z hz := by rw [spare_wave]; exact g.velocity z hz
  poles y hy := by
    have dy := g.radius hy
    obtain ⟨w⟩ := Request.PoleAPI.poles g.at_loc dy.ne_zero (norm_lt g.ram dy) h⁻¹
    let q : Poles (TiltK p) := ⟨w.n, w.pos, w.pole⟩
    refine ⟨q, fun i => (w.near i).trans ?_, ?_⟩
    · rw [dy.norm_eq]
      unfold pRad
      rw [← Real.rpow_mul_natCast (by positivity), neg_mul, inv_mul_cancel₀]
      exact_mod_cast g.ram.ne'
    rintro z hz hz' _ hr ⟨d,rfl⟩ hd
    refine Weight.ext <| g.fulfills.close (isRoot g.ram (g.radius hz)) (isRoot g.ram dy)
      (mul_nonneg (mul_pos g.scale g.width).le (g.tol.le.trans hr.1)) (d := d) ?_ ?_
    · have h := product q z hz'
      rw [hd] at h
      exact (w.contact z (norm_lt g.ram (g.radius hz)) d hr.2).mpr h.le
    · rw [g.rate]; exact le_rfl


variable [Zero H]

theorem Stock.advances (g : c.Stock rail h T)
    (ho : ∀ i, (c.z i, c.t.price - c.δ) ∈ c.t.market.allows h) :
    (c.kiosk hm).surge.Advances rail c.σ c.δ (3*T) := by
  intro i a ha
  let γ := c.t.price - c.δ
  let t := c.σ*c.L*γ
  let s := 1 - a/c.L
  have ht : 0 < t := mul_pos (mul_pos g.scale g.width) (g.tol.trans_le (ho i).2.1)
  have hs : s ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one g.width).mpr (ha.2.trans_lt g.more)),
      sub_le_self _ (div_nonneg ha.1 g.width.le)⟩
  have hz := isRoot g.ram (g.radius (ho i).1)
  obtain ⟨d,hd⟩ := exists_rat_gt γ
  have hb := g.fulfills.strip_le hz ht.le (g.hits i d)
    (by rw [g.rate]; exact mul_le_mul_of_nonneg_left hd.le (mul_pos g.scale g.width).le) hs
  have he : c.L * (1-s) = a := by
    dsimp [s]; rw [sub_sub_cancel, mul_div_cancel₀ _ g.width.ne']
  rw [g.level _ _ ⟨hs.1.le,hs.2⟩, he] at hb
  let Q := v.canSpec.prismEval e A
  have hq : Q.strip 0 (s*t) (rail i a) ≤ c.act (c.z i) t := by
    apply Weight.val_le.mp
    rw [v.canSpec.strip_prismEval _ _ (mul_nonneg hs.1.le ht.le)]
    exact hb
  have hm := shift_mono hq (le_refl (-t))
  have hγ : s*t + -t = -(c.σ*γ)*a := by
    rw [← he]
    unfold t
    ring
  rw [Q.shift_strip, zero_add, hγ] at hm
  exact ⟨-t,hm⟩

end Counter

/-- Joint rank consequence needed from P1. -/
class WordRankLaw : Prop where
  rank {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C]
    {S : LMS C} {A : Row C}
    {U : Set (BLine (TiltK p))} {m}
    (ho : IsOpen U) (joint : Jensen.On S U m)
    {I : Type} (s : Finset I) (f : I → TiltK p → S A)
    (h : ∀ i ∈ s, Jensen.Expr S (HarmOn U) m (f i)) :
    WPSHOn U (fun z => rk (pile 0 s (fun i => f i z)))

/-- Markable passive path at a point, in a line study. -/
def Markable (S : Study (TiltK p))
    (m : Study (TiltK p) → Set (BLine (TiltK p)) → Rack.Gens e.system (TiltK p))
    (x : BLine (TiltK p)) (f : TiltK p → e.system B) : Prop :=
  ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ U ⊆ O, S.Domain U → Jensen.Expr e.system (HarmOn U) (m S U) f

namespace Counter

structure Visible (c : Counter p e A B F I H) (S : Study (TiltK p))
    (m : Study (TiltK p) → Set (BLine (TiltK p)) → Rack.Gens e.system (TiltK p)) : Prop where
  line : S.Domain univ
  coord : S.RegOn univ id
  joint : ∀ ⦃S U⦄, Study.Domain S U → Jensen.On e.system U (m S U)
  active : ∀ a, c.stream.Visible e A.dim_pos a m
  passive j : j ≤ c.t.market.top → ∀ x ∈ c.t.market.dom,
    Markable S m x (fun z => (c.put (c.t.passive j z)).val)
  open_dom : IsOpen c.t.market.dom

variable {c : Counter p e A B F I H} {S : Study (TiltK p)}
  {m : Study (TiltK p) → Set (BLine (TiltK p)) → Rack.Gens e.system (TiltK p)}
  {rail : I → ℝ → A.bdl.Cut} {h T : ℝ}
open Filter _root_.Topology

omit [EvalRank] [EvalConvolution] [HaveCanSpec] [R.Full] in
theorem Visible.act_ray [BT.AptAPI.{0}] (hv : c.Visible S m) {z}
    (hn : 0 < c.ram) (hd : Depth p z (c.ram:ℝ)⁻¹) : IsGeoRay (c.act z) :=
  c.stream.display_ray ⟨_,hv.line⟩ hv.active hv.joint (isRoot hn hd)

variable (hm : B.dim = 1)

omit [LMS.RevalueAPI] [EvalRank] [EvalConvolution] [HaveCanSpec] in
private theorem weight_pile
    {X : Type} [Lattice X] [Ranked X] [BT X] [Zero X]
    {d : PosReal} (s : Finset I) (f : I → Weight d X) :
    (pile 0 s f).val = pile 0 s (fun i => (f i).val) := by
  classical
  induction s using Finset.induction with
  | empty => rw [pile_empty, pile_empty]; rfl
  | insert _ _ _ ih => rw [pile_insert, pile_insert, ← ih]; rfl

theorem Stock.analytic [WordRankLaw] (g : c.Stock rail h T) (hv : c.Visible S m) :
    (c.kiosk hm).wave.Analytic h := by
  intro α j hj x hx J s z r hz hr hr'
  obtain ⟨O,hO,hxO,hpass⟩ := hv.passive j hj x hx
  have ev : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, HarmAt y (r i) ∧ ∀ u, pt u = y → r i u ∈ rates h := by
    rw [eventually_all_finset]
    intro i hi
    refine (hr i hi).eventually.and ?_
    simpa [BLine.cn, eventually_comap, eq_comm] using hr' i hi
  obtain ⟨U,hxU,ho,hU⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem (hO.mem_nhds hxO) (hv.open_dom.mem_nhds hx)) ev)
  have hd := hv.line.mono ho (subset_univ U)
  let w := (c.kiosk hm).wave
  let P (i : J) (y : TiltK p) : e.Total (A * B) := w.point α j (z i y, r i y)
  have words (i) (hi : i ∈ s) :
      Jensen.Expr e.system (HarmOn U) (m S U) (fun y => (P i y).val) := by
    have ha : S.RegOn U (z i) := by
      rcases hz i hi with e | ⟨_,_,e⟩ <;> rw [e]
      · exact hv.coord.mono (subset_univ U)
      · exact Study.regOn_const _
    have hdpth y (hy : pt y ∈ U) : Depth p (z i y) (c.ram:ℝ)⁻¹ := by
      apply g.radius
      rcases hz i hi with e | ⟨_,hh,e⟩ <;> rw [e]
      · exact (hxU hy).1.2
      · exact hh
    have ht := mul_pos g.scale g.width
    let a : Scope :=
      ⟨(c.ram:ℚ)⁻¹, inv_pos.mpr (by exact_mod_cast g.ram),
       w.t h⁻¹, mul_pos ht (inv_pos.mpr g.tol), ∅⟩
    let d : Cue p := ⟨fun y => cpTeich (z i y), fun y => w.t (r i y)⟩
    have hg : d.Good S U a := by
      refine ⟨ha.cpTeich hd.sub (fun y hy => ?_), fun y hy => ((hxU hy).2 i hi).1.const_mul _,
        fun hy => thick (hdpth _ hy), fun hy => ?_⟩
      · filter_upwards [(tendsto_pt_cn y).eventually (ho.mem_nhds hy)] with t ht
        exact (norm_lt g.ram (hdpth t ht)).le
      · obtain ⟨h₁,h₂⟩ := ((hxU hy).2 i hi).2 _ rfl
        exact ⟨(mul_pos ht (g.tol.trans_le h₁)).le, mul_le_mul_of_nonneg_left h₂ ht.le⟩
    have hp : Jensen.Expr e.system (HarmOn U) (m S U)
        (fun y => (c.put (c.t.passive j (z i y))).val) := by
      rcases hz i hi with e | ⟨_,_,e⟩ <;> rw [e]
      · exact hpass U (fun _ hy => (hxU hy).1.1) hd
      · exact .const _
    let b : TiltK p → ℝ := fun _ => w.bias α j
    have hb : HarmOn U b := fun _ _ => harmAt_const _
    have hdg : HarmOn U (fun y => -d.t y) := fun y hy => (hg.harm y hy).neg
    have hxa : Jensen.Expr e.system (HarmOn U) (m S U) (A := A)
        (c.stream.play e A.dim_pos d) := .var (hv.active a hd hg)
    have H := Rack.Word.mul (.shift hb (.shift hdg hxa)) hp
    exact H

  have hw := WordRankLaw.rank ho (hv.joint hd) s (fun i y => (P i y).val) words x hU
  have hdim : 0 ≤ (A*B).dim / (c.u*c.σ) :=
    div_nonneg (A*B).dim_pos.le (mul_nonneg g.u.le g.scale.le)
  convert hw.const_mul hdim using 1
  ext y
  classical
  rw [Wave.cost, orders, pile_image]
  change rk (pile 0 s (fun i => P i y)) / (c.u*c.σ) = _
  rw [Weight.rk_def, weight_pile, Row.coe_dimPos]
  ring

theorem Stock.kiosk_good [Request.PoleAPI] [WordRankLaw]
    [Fintype I] [Zero H] [MetricSpace H] (g : c.Stock rail h T)
    (hv : c.Visible S m)
    {raw : I → ℝ → H} {C η D : ℝ}
    (ht : c.t.Valid p h T c.z (fun _ => c.δ) c.σ raw C η D)
    (hi : Isometry c.put) (hz : c.put 0 = 0) (hr : ∀ v, rk (c.put v) = 0) :
    (c.kiosk hm).Good p h T raw C η D :=
  ⟨ht, g.active hm, g.analytic hm hv, hi, hz, hr⟩

end Counter
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
