module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Outlines
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Brim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Summon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Shade
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint.Brush
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still

/-!
# Uniform reservoir tax rate

Estimate first on each plumb slice, then reframe the actual event using
any sufficiently high level for the badge in question.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint

set_option autoImplicit false
open _root_.CategoryTheory Filter AG Space Layer Shape

variable {R : Roster} {S : Shape R}

open Axle Watermark

section

variable {k : Type} [CommRing k]

lemma val_pow (V : ValEnv k) {z : V.R} (hz : z ≠ 0) (n : ℕ) :
    V.val (V.ι (z ^ n)) = n * V.val (V.ι z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,V.ι_mul,V.val_mul (V.ι_eq_zero.not.mpr (pow_ne_zero _ hz))
      (V.ι_eq_zero.not.mpr hz),ih,Nat.cast_succ,add_mul,one_mul]

lemma ideal_bound {ι : Type} [Nonempty ι] {n : ℕ} (V : ValEnv k) {J : Ideal V.R}
    (fg : J.FG) (ne : J ≠ ⊥) {f : ι → V.R} (pow : J ^ n ≤ Ideal.span (Set.range f))
    {r : ℝ} (bound : ∀ i, f i ≠ 0 → r ≤ V.val (V.ι (f i))) :
    r ≤ n * V.vIdeal J := by
  obtain ⟨x,hx,rfl⟩ := V.exists_gen fg ne
  rw [V.vIdeal_span hx, ← val_pow V hx]
  have hn := pow_ne_zero n hx
  have h := pow (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton x)) n)
  rw [Ideal.span_range_eq_iSup, Submodule.mem_iSup_of_directed] at h
  · obtain ⟨i,hi⟩ := h
    have d := Ideal.mem_span_singleton.mp hi
    exact (bound i (ne_zero_of_dvd_ne_zero hn d)).trans (V.val_le_of_dvd d hn)
  · exact Std.Total.directed (fun i => Ideal.span {f i})

end

variable {l : ℕ} {Z : Set (Strip S l).Pt} {I : QIdeal (Oplus S l).space}

lemma bare (h : Border Z) (g : Tax Z I) (b : Badge S R.home) :
    I.val (b.low l,(0 : R.Coord R.home),b.low l) = ⊥ := by
  apply le_bot_iff.mp
  apply (I.mem_vanishing _ ⊥).mp
  rw [g.vanishing]
  refine ⟨(Parameter.point_zeroSet ..).mpr (map_zero (core.proj R.p _).hom),?_⟩
  erw [Set.mem_preimage,ptMap_point]
  have hb := shade_self b l
  rw [← h.fiber,Set.mem_preimage,spot_point,ptMap_point,insertLeft_app,
    fromBase_baseAlg,Space.map_id] at hb
  exact hb

lemma slice [NeZero l] (h : Border Z) (g : Tax Z I) :
    ∃ c > (0 : ℝ), ∀ (b : Badge S R.home) (D : Setting R)
      (V : ValEnv R.k) (u : R.line V.R) (hu : core.proj R.p _ u ≠ 0) (z : land S V.R),
      c * (wide b D).axle.poly V ⟨(u,z),hu⟩ ≤
        bill I (b.low l) V ⟨(u,(S.forget le_top).app (b.plumb.app z)),hu⟩ := by
  obtain ⟨n,pn,hn⟩ := brush I g.fg
  have pn' : (0 : ℝ) < n := by exact_mod_cast pn
  refine ⟨_, inv_pos.mpr pn', fun b D V u hu z => (inv_mul_le_iff₀ pn').mpr ?_⟩
  have sup : I.vanishing ⊆ ((Oplus S l).param 0).sec.zeroSet := by
    rw [g.vanishing]; exact Set.inter_subset_left
  refine ideal_bound V (g.fg _) (VHeight.ofIdeal_ne sup V _ ?_)
    (hn b (bare h g b) u z) ?_
  · exact hu
  obtain ⟨first,more⟩ := (wide b D).f.le_iff.mp
    (le_refl ((wide b D).f.glint.height V ⟨(u,z),hu⟩))
  rintro (_|j) ne
  · exact first.trans (mul_le_of_le_one_left (V.val_nonneg (V.ι_eq_zero.not.mpr hu))
      (by show (1 : ℝ)/4 ≤ _; norm_num))
  obtain ⟨i,rfl⟩ := bijective_toRung.2 j
  rw [← mul_one ((wide b D).axle.poly V ⟨(u,z),hu⟩)]
  exact more i ne

variable {F : FieldOver R.toGround}

lemma tax_nudge (g : Tax Z I) (b : S.atlas l R.home) (t : unitBall F.K) :
    AtNudge t (bill I b) (thin S) 0 := by
  intro x _ e a ha _ _
  exact congrArg F.naturalEnv.vIdeal
    (g.nudge ((insertLeft b _).app x) e a ha)

lemma lower {m : ℕ} (le : (l : ℕ∞) ≤ m)
    {x y : S.atlas ⊤ F.ring} {a : S.Actor m F.ring} {ha : a.Fits 0}
    (e : ha.act (low m x) = low m y) :
    (ha.lower le).act (low l x) = low l y := by
  have h := congrArg (S.forget le).app e
  simpa only [ha.forget_act, low, forget_forget] using h

section
variable [AxleLaw S] [ShadeLaw S] [PlumbAxleLaw S]
variable {A : Ordnance S} {C : Scene S F} {t : unitBall F.K}

/-- On a nonzero reservoir event we may compute the price on the wide plumb slice. -/
lemma strike (k : Keys S) (sp : Springboard S) (take : Takes S)
    (b : Badge S R.home) (act : A.Active C t)
    (u : R.line F.ring) (hu : core.proj R.p _ u = (t : F.ring)) (ne : core.proj R.p _ u ≠ 0)
    (y : C.Framed) (i : A.D.Stone)
    (pay : (A.reservoirBasin b.coast).stoneHeight y.strings i ≠ 0)
    (l : ℕ) :
    ∃ (z : land S F.ring) (a : S.Actor l F.ring) (ha : a.Fits 0),
      ha.act (low l y.pilot.data) = low l (b.plumb.app z) ∧
      (A.reservoirBasin b.coast).stoneHeight y.strings i =
        (wide b A.D).axle.poly F.naturalEnv ⟨(u,z),ne⟩ := by
  let p := wide b A.D
  have good := p.good
  have w := p.weather k.pixel k.head act.nonzero act.small act.depth
  obtain ⟨v,⟨r⟩⟩ := sp A.D l
  let X : Screen A.D S := ⟨_,r⟩
  have ex : X.Exhibits p.axle.b p.axle.U := by
    change X.Exhibits _ Set.univ
    intro _ _ _
    simp only [full_window, Set.mem_univ]
  obtain ⟨n,g⟩ := AxleLaw.turn good ⟨_,_,_,_,w⟩ v ex
  -- Choose a high level here only; no uniformity in this choice is needed.
  obtain ⟨m,nm,lm,hair,ab⟩ := ((eventually_ge_atTop n).and ((eventually_gt_atTop l).and
    ((good.isolated.hair good.zero).and (ShadeLaw.often (S := S))))).exists
  have : NeZero m := ⟨(Nat.zero_le l |>.trans_lt lm).ne'⟩
  obtain ⟨vm,⟨rm⟩⟩ := sp A.D m
  let f := (plain S m).forgetPlain lm.le
  obtain ⟨h,tur⟩ := g ⟨_,rm⟩ ⟨⟨f,rfl,f.reads_plain ..⟩⟩ vm nm 0
  have price := (brim k tur).pays act rm y i (u,_) ne (arrived act.small hu rm _ _)
  have win : i ∈ p.axle.window := by
    change i ∈ A.D.plaques.extend Set.univ
    rw [full_window]
    exact Set.mem_univ _
  obtain ⟨z,a,ha,e,q⟩ := glaze ab take hair tur w win hu ne _ (price.trans_ne pay)
  have le := ENat.natCast_le_natCast.mpr lm.le
  exact ⟨z,_,ha.lower le,lower le e,price.symm.trans q⟩

end

public theorem coat [AxleLaw S] [ShadeLaw S] [PlumbAxleLaw S]
    (k : Keys S) (sp : Springboard S) (take : Takes S) :
    Paints S := by
  unfold Paints
  filter_upwards [eventually_gt_atTop 0] with l pos
  have : NeZero l := ⟨pos.ne'⟩
  intro Z h I g
  obtain ⟨c,pc,bound⟩ := slice h g
  refine ⟨c,pc,?_⟩
  rintro b A F C t act r y i ⟨u,x⟩ ne ar
  obtain eq | pay := eq_or_ne ((A.reservoirBasin b.coast).stoneHeight y.strings i) 0
  · rw [eq,mul_zero]
    exact VHeight.ofIdeal_nonneg _ _
  have hx : x = low l y.pilot.data := ar.data
  subst x
  have hu : core.proj R.p _ u = (t : F.ring) := ar.param
  obtain ⟨z,a,ha,e,q⟩ := strike k sp take b act u hu ne y i pay l
  rw [q]
  refine le_trans ?_ (invariant (tax_nudge g (b.low l) t) hu ne ha e).symm.le
  exact bound b A.D F.naturalEnv u ne z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Paint
