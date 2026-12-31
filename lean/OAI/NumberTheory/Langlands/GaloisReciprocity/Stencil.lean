module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tariff
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Testing clear backing, PP and metric closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L} {t : Terrain}

lemma frame_of_mass (hL : t.L ≤ L) {w} (hw : 0 < w) :
    ∃ X : t.Frame L, X.val.mass = w ∧ X.val.band.len = t.L := by
  let I : FBand L := ⟨0,t.L,t.L_pos,by simpa⟩
  have e : I.len = t.L := by simp [I,FBand.len]
  have s : I.len < 2 * t.L := by linarith [t.L_pos]
  exact ⟨⟨⟨I,_,div_pos hw I.len_pos⟩,s⟩, div_mul_cancel₀ _ I.len_pos.ne',e⟩

lemma Fit.tape_zero (H : Fit T) (x : (T.T 0).Cut) : x = ⊥ := by
  have e : (T.T 0).rank = 0 := by rw [H.rankT le_rfl,mul_zero]
  exact (R.rank_eq_zero.mp e).onlyCut

namespace Glyph

/-- At width equal to mass, evaluation reads off the only possible backing cut. -/
def print (x : Glyph t T) (Y : t.Frame L) (w : ℝ) : (T.T w).Cut :=
  (T.evG Y w).push (x Y w)

def Stencil (x : Glyph t T) : Prop :=
  ∀ (Y : t.Frame L) (w), Y.val.mass = w →
    (T.T w).Clear (print x Y w) ∧ ∀ X, print x X w ≤ print x Y w

variable [Full R] [ETape.RankAPI]
variable (H : Fit T) {x : Glyph t T}
include H

lemma Backed.stencil (h : x.Backed .full) : x.Stencil := by
  obtain ⟨r,b,k⟩ := h
  intro Y w e
  subst w
  rw [print,k.mass H Y rfl]
  exact ⟨k.clear Y.val.mass_pos.le,fun X => k.ev trivial Y.val.mass_pos.le⟩

lemma Stencil.backed (h : x.Stencil) (hL : t.L ≤ L)
    (s : x.Stable .full) {r : ℝ} (rate : ∀ X w, rk (x X w) = r * X.val.mass) :
    x.Backed .full := by
  have point (w) : ∃ b : (T.T w).Cut, 0 ≤ w →
      (T.T w).Clear b ∧ rk b = r * w ∧ (∀ X, print x X w ≤ b) ∧ ∃ Y, print x Y w = b := by
    rcases lt_trichotomy w 0 with l|e|g
    · exact ⟨⊥,fun p => absurd p (not_le.mpr l)⟩
    · subst w
      obtain ⟨Y,-⟩ := frame_of_mass hL zero_lt_one
      refine ⟨⊥,fun _ => ⟨(T.T _).d_bot,?_,fun _ => (H.tape_zero _).le,Y,H.tape_zero _⟩⟩
      rw [mul_zero]; exact (len _).sb_bot _
    · obtain ⟨Y,e,-⟩ := frame_of_mass hL g
      obtain ⟨c,a⟩ := h Y w e
      refine ⟨_, fun _ => ⟨c, ?_, a, Y, rfl⟩⟩
      calc
        rk _ = rk (x Y w) := (len _).sb_push_monic (H.ev_mass _ e).monic _
        _ = _ := by rw [rate,e]
  choose b k using point
  refine ⟨r,b,⟨fun h => (k _ h).1,fun h => (k _ h).2.1,
    fun _ => rate _ _, ?_,fun _ h => (k _ h).2.2.1 _⟩⟩
  intro p u w hu uw
  obtain ⟨Y,e⟩ := (k w (hu.trans uw)).2.2.2
  rw [← e,print,← Mor.seq_push,H.ev_radT _ _ hu uw,Mor.seq_push,s p trivial trivial uw]
  exact (k u hu).2.2.1 Y

end Glyph

lemma Glyph.closed_stencil [Coherent R] (H : Fit T)
    {α : Type*} [TopologicalSpace α] (g : α → Glyph t T)
    (hg : ∀ X w, Continuous (fun a => g a X w)) :
    IsClosed {a | (g a).Stencil} := by
  have cont (X w) : Continuous (fun a => (g a).print X w) :=
    (T.evG X w).continuous_push.comp (hg X w)
  unfold Stencil
  simp only [Set.ofPred_forall,Set.ofPred_and]
  refine isClosed_iInter fun Y => isClosed_iInter fun w => isClosed_iInter fun h => ?_
  have hw : 0 ≤ w := h ▸ Y.val.mass_pos.le
  let : OrderClosedTopology (T.T w).Cut := RankMetric.orderClosedTopology _
  exact ((Capped.closed_clear (H.neutral hw)).preimage (cont Y w)).inter
    (isClosed_iInter fun X => isClosed_le (cont X w) (cont Y w))

open Packet

lemma clear_term (A : R.Bundle) (n : ∀ k, (A.array k).Neutral)
    {V : Mat → Type} (x : ∀ {k}, V k → (A.array k).Cut)
    (h : ∀ {k} (v : V k), (A.array k).Clear (x v))
    {k} (e : PPTerm V k) :
    (A.array k).Clear ((⟨A.genArrays,x⟩ : Page V R.G).term e) := by
  let F : Page V R.G := ⟨A.genArrays,x⟩
  suffices p : Covers (A.array k) 0 (F.term e) 0 from p.is_clear (n _)
  have c (a) : Capped (A.array a) 0 := Capped.neutral (n _)
  have i {a b} (f : Mor a b) :
      (A.array _).Integral (A.array _) (A.genArrayMat f) := ⟨A.objArrayMat f,rfl⟩
  have t (a) : Covers (A.array a) 0 ⊤ 0 := Covers.top (by rw [(n a).deg];norm_num)
  induction e with
  | var v => exact Covers.clear (h v)
  | top => exact t _
  | bot => exact Covers.bot
  | sup _ _ p q => exact (p.sup q (c _)).mono (by norm_num)
  | inf _ _ p q => exact (p.inf q (c _)).mono (by norm_num)
  | map f _ p => exact p.push (i f) (c _)
  | pre f _ p => exact ((t _).pull p (i f) (c _)).mono (by norm_num)

lemma Paint.Warm.stencil [Full R] [ETape.RankAPI] {σ : Roster}
    {g : Paint σ t T} (H : Fits T) (h : g.Warm .full)
    {k} (e : PPTerm σ.H k) :
    Glyph.Stencil (T := T.array k) (fun X w => g.gen X w (e.rename σ.hv)) := by
  intro Y w hw
  let b : ∀ {a}, σ.H a → ((T.T w).array a).Cut :=
    fun v => (g.glyph (σ.hv v)).print Y w
  let A : Page σ.H R.G := ⟨(T.T w).genArrays,b⟩
  let F (X) := (g.face X w).rename σ.hv
  let f (X) : AT (F X).base A.base := gArrow _ _ (T.ev X w)
  have p {a} (v : σ.H a) := ((h.backed v).stencil (H a) Y w hw)
  have s (X) : (F X).Sends A (f X) := fun _ v => (p v).2 X
  have q := Page.term_push (F Y) A (f Y)
    (fun a => (H a).ev_mass _ hw) (fun _ => rfl) e
  have r (X) : (F X).term e = g.gen X w (e.rename σ.hv) :=
    (Page.rename_term ..).trans (Paint.face_term ..)
  rw [r Y] at q
  change Glyph.print (T := T.array k) (fun X w => g.gen X w _) Y w = _ at q
  rw [q]
  have pos : 0 ≤ w := hw ▸ Y.val.mass_pos.le
  refine ⟨clear_term _ (fun a => (H a).neutral pos) b (fun v => (p v).1) e, fun X => ?_⟩
  have le := (s X).term e
  rw [r X] at le
  exact le

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Cost approximation and PP closure
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T U : ETape P L} {t : Terrain}

namespace Glyph

variable {r ε δ c d : ℝ} {x y : Glyph t T} {z : Glyph t U}

lemma pays_iff :
    x.Pays .full r ε c ↔
      ∀ X : t.Frame L, X.val.band.len = t.L →
        ∃ y, dist (x X 0) y ≤ ε * r * X.val.age ∧
          Covers (T.S X 0) (shift X.val) y (budget X.val r c) := Iff.rfl

lemma exact_pay (h : ∀ X : t.Frame L, X.val.band.len = t.L →
    Covers (T.S X 0) (shift X.val) (x X 0) (budget X.val r c)) :
    x.Pays .full r 0 c := by
  rw [pays_iff]
  exact fun X hX => ⟨_,by simp, h X hX⟩

lemma Pays.bot : Pays (fun _ _ => ⊥ : Glyph t T) .full r 0 0 := by
  apply exact_pay
  intro X _
  simp only [budget,zero_mul]
  exact Covers.bot

lemma Pays.relax (h : x.Pays .full r ε c) (hr : 0 ≤ r) (hc : c ≤ d)
    (hd : ∀ X : t.Frame L, X.val.band.len = t.L →
      dist (x X 0) (y X 0) ≤ (δ-ε) * r * X.val.age) : y.Pays .full r δ d := by
  rw [pays_iff]
  intro X hX
  obtain ⟨w,e,b⟩ := pays_iff.mp h X hX
  refine ⟨w,(dist_triangle _ (x X 0) _).trans ?_,b.mono (budget_mono hr hc _)⟩
  rw [dist_comm (y _ _)]
  apply le_trans (add_le_add (hd X hX) e)
  exact le_of_eq (by ring)

lemma Pays.weaken (h : x.Pays .full r ε c) (hr : 0 ≤ r) (hd : ε ≤ δ) :
    x.Pays .full r δ c :=
  h.relax hr le_rfl fun X _ => by
    rw [dist_self]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) hr) X.val.pos.le

lemma Pays.cheap (h : x.Pays .full r 0 c) (hr : 0 ≤ r) : x.Cheap .full r :=
  fun _ e => ⟨_, h.weaken hr e.le⟩

lemma Fit.fund_top (H : Fit T) (hr : 0 < r) :
    ∃ k, ∀ X : t.Frame L, X.val.band.len = t.L →
      Covers (T.S X 0) (shift X.val) ⊤ (budget X.val r k) := by
  obtain ⟨c,h⟩ := H.cheap
  use tariff c 0 t.L * T.mult / r
  intro X hx
  rw [budget_scale _ hr.ne',← congrArg (tariff c 0) hx]
  exact H.tariff_slot h _ (by ring)

lemma Cheap.bot (hr : 0 ≤ r) : Cheap (fun _ _ => ⊥ : Glyph t T) .full r :=
  Pays.bot.cheap hr

lemma Cheap.top (H : Fit T) (hr : 0 < r) : Cheap (fun _ _ => ⊤ : Glyph t T) .full r := by
  obtain ⟨c,h⟩ := Fit.fund_top (t := t) H hr
  apply Pays.cheap (c := c) _ hr.le
  exact exact_pay h

variable [Full R] [ETape.DepthAPI]

lemma Pays.inf (hx : x.Pays .full r ε c) (hy : y.Pays .full r δ d) (H : Fit T) :
    Pays (T := T) (fun X w => x X w ⊓ y X w) .full r (ε+δ) (c+d) := by
  rw [pays_iff]
  intro X hX
  obtain ⟨u,e,b⟩ := pays_iff.mp hx X hX
  obtain ⟨v,g,m⟩ := pays_iff.mp hy X hX
  rw [budget_add,add_mul,add_mul]
  refine ⟨_,le_trans ?_ (add_le_add e g), b.inf m (H.capped _ le_rfl)⟩
  exact (le_add_of_nonneg_left dist_nonneg).trans (dist_sup_add_dist_inf _ _ _ _)

lemma Cheap.inf (hx : x.Cheap .full r) (hy : y.Cheap .full r) (H : Fit T) :
    Cheap (T := T) (fun X w => x X w ⊓ y X w) .full r := by
  intro ε e
  obtain ⟨_,p⟩ := hx _ (half_pos e)
  obtain ⟨_,q⟩ := hy _ (half_pos e)
  rw [← add_halves ε]
  exact ⟨_,p.inf q H⟩

lemma Pays.sup (hx : x.Pays .full r ε c) (hy : y.Pays .full r δ d) (H : Fit T) :
    Pays (T := T) (fun X w => x X w ⊔ y X w) .full r (ε+δ) (c+d) := by
  rw [pays_iff]
  intro X hX
  obtain ⟨u,e,b⟩ := pays_iff.mp hx X hX
  obtain ⟨v,g,m⟩ := pays_iff.mp hy X hX
  rw [budget_add,add_mul,add_mul]
  refine ⟨_,le_trans ?_ (add_le_add e g), b.sup m (H.capped _ le_rfl)⟩
  exact (le_add_of_nonneg_right dist_nonneg).trans (dist_sup_add_dist_inf _ _ _ _)

lemma Cheap.sup (hx : x.Cheap .full r) (hy : y.Cheap .full r) (H : Fit T) :
    Cheap (T := T) (fun X w => x X w ⊔ y X w) .full r := by
  intro ε e
  obtain ⟨_,p⟩ := hx _ (half_pos e)
  obtain ⟨_,q⟩ := hy _ (half_pos e)
  rw [← add_halves ε]
  exact ⟨_,p.sup q H⟩

variable (f : ∀ (X : t.Frame L) w, Mor (T.S X w).gen (U.S X w).gen)

lemma Cheap.push (hx : x.Cheap .full r)
    (hf : ∀ X, (T.S X.val 0).Integral (U.S X.val 0) (f X 0))
    (H : Fit T) :
    Cheap (T := U) (fun X w => (f X w).push (x X w)) .full r := by
  intro ε e
  obtain ⟨c,h⟩ := hx ε e
  refine ⟨c,pays_iff.mpr fun X hX => ?_⟩
  obtain ⟨u,l,b⟩ := pays_iff.mp h X hX
  exact ⟨_,((f X 0).dist_push_le _ _).trans l, b.push (hf _) (H.capped _ le_rfl)⟩

lemma Cheap.pull (hz : z.Cheap .full r)
    (hf : ∀ X, (T.S X.val 0).Integral (U.S X.val 0) (f X 0))
    (hr : 0 < r) (H : Fit T) (G : Fit U) :
    Cheap (T := T) (fun X w => (f X w).pull (z X w)) .full r := by
  intro ε e
  obtain ⟨c,h⟩ := hz ε e
  obtain ⟨d,p⟩ := Fit.fund_top (t := t) H hr
  refine ⟨d+c,pays_iff.mpr fun X hX => ?_⟩
  obtain ⟨u,l,b⟩ := pays_iff.mp h X hX
  rw [budget_add]
  exact ⟨_,((f X 0).dist_pull_le _ _).trans l, (p X hX).pull b (hf _) (G.capped _ le_rfl)⟩

end Glyph

lemma Paint.Warm.cheap_term [Full R] [ETape.DepthAPI]
    {σ : Roster} {g : Paint σ t T} (h : g.Warm .full)
    (H : Fits T) (hp : 0 < T.mult) {k} (e : PPTerm σ.V k) :
    Glyph.Cheap (T := T.array k) (fun X w => g.gen X w e) .full T.mult := by
  induction e with
  | var x => exact h.cheap x
  | top => exact Glyph.Cheap.top (H _) hp
  | bot => exact Glyph.Cheap.bot hp.le
  | sup _ _ i j => exact i.sup j (H _)
  | inf _ _ i j => exact i.inf j (H _)
  | @map a b f x i =>
    exact Glyph.Cheap.push (T := T.array a) (x := fun X w => g.gen X w x) (U := T.array b)
      (fun X w => (T.S X w).genArrayMat f) i
      (fun X => ⟨(T.S X 0).objArrayMat f, rfl⟩) (H _)
  | @pre a b f x i =>
    exact Glyph.Cheap.pull (U := T.array b) (z := fun X w => g.gen X w x) (T := T.array a)
      (fun X w => (T.S X w).genArrayMat f) i
      (fun X => ⟨(T.S X 0).objArrayMat f, rfl⟩) hp (H _) (H _)

namespace Glyph

variable {α : Type*} [MetricSpace α] {g : α → Glyph t T} {r : ℝ}

lemma relax_of_dist (hr : 0 ≤ r)
    (hg : ∀ x y X w, dist (g x X w) (g y X w) = dist x y * (r * X.val.mass))
    {ε δ c d x y} (hx : Pays (g x) .full r ε c)
    (le : ε + dist x y ≤ δ) (cd : c ≤ d) : Pays (g y) .full r δ d := by
  refine hx.relax hr cd fun X hX => ?_
  rw [hg,mul_assoc]
  have age := X.val.pos
  have m := X.val.mass_pos
  have : dist x y ≤ δ - ε := by linarith
  calc
    _ ≤ dist x y * (r * X.val.age) := by
      gcongr
      rw [Box.mass,hX]
      simpa using mul_le_mul_of_nonneg_left (show t.L ≤ 1 by linarith [t.L_le]) age.le
    _ ≤ _ := by gcongr

lemma closed_cheap (hr : 0 ≤ r)
    (hg : ∀ x y X w, dist (g x X w) (g y X w) = dist x y * (r * X.val.mass)) :
    IsClosed {x | Cheap (g x) .full r} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx ε e
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx _ (half_pos e)
  obtain ⟨c,h⟩ := hy _ (half_pos e)
  exact ⟨c, relax_of_dist hr hg h (by rw [dist_comm]; linarith) le_rfl⟩

end Glyph

end OAI.NumberTheory.Langlands.GaloisReciprocity
