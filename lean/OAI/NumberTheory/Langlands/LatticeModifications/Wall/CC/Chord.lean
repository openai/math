module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy.WavyAction
import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.TateEval
import OAI.AlgebraicGeometry.Langlands.Berk.Levels
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Chord comparison for a pinched pair
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Berk

variable {C : Scene S F}

private abbrev disk (F : FieldOver R.toGround) := TateAlg Unit F.K
private abbrev X : disk F := TateAlg.X ()

private lemma compare {b : ℝ} (hb : 0 ≤ b) {w u} (hu : C.Wavy b w u)
    (hn : ∀ x, 0 ≤ u x)
    (P : unitBall F.K → C.Strings)
    (probe : ∀ (Z : (F.perf (disk F)).ball), ‖Z‖ < 1 →
      ∃ a : C.FlatArc (disk F), ∀ p, a.strings p = P ((F.eval p).ball Z))
    (x y : unitBall F.K) (hy : 0 < ‖y‖) (hyx : ‖y‖ ≤ ‖x‖) (hx : ‖x‖ < 1)
    (m : ℝ) (hm : ∀ z, ‖z‖ = ‖y‖ → ↑m ≤ u (P z)) :
    ↑((-Real.log ‖x‖) / (-Real.log ‖y‖) * m) ≤ u (P x) := by
  have hx' := hy.trans_le hyx
  let t := max 0 m
  have hn' (s) := ne_of_gt (lt_of_lt_of_le (show (⊥:EReal) < 0 from EReal.bot_lt_zero) (hn s))
  refine le_trans (b := (clip t (u (P x)) : EReal)) ?_ (clip_le_self (hn' _))
  apply EReal.coe_le_coe_iff.mpr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let d := m / (-Real.log ‖y‖)
  have eq : d * Real.log ‖y‖ = -m := by
    unfold d
    rw [div_neg, neg_mul, div_mul_cancel₀ _ (Real.log_neg hy (hyx.trans_lt hx)).ne]
  have he := (show ContinuousAt (fun s => ε + d * Real.log s) 1 from by fun_prop (disch:=norm_num)).eventually
    (le_mem_nhds (show 0 < ε + d * Real.log 1 by simpa))
  obtain ⟨l,ll,hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds he)
  obtain ⟨r, lower, upper⟩ := BLine.exists_norm_between F.K
    (le_max_of_le_right hx'.le) (max_lt ll hx)
  have out : 0 ≤ ε + d * Real.log ‖r‖ := hl ⟨(le_max_left ..).trans_lt lower,upper⟩
  have xr := (le_max_right ..).trans_lt lower
  obtain ⟨c,rc,hc⟩ := BLine.exists_norm_between F.K (hx'.trans xr).le upper
  have cp := hx'.trans (xr.trans rc)

  let W := Ban.of F.K (disk F) (c • X)
  have hw : ‖W‖ < 1 := (Ban.norm_of_le _).trans_lt (by
    simpa [norm_smul,X,TateAlg.norm_X] using hc)
  let Z : (F.perf (disk F)).ball := ⟨W,hw.le⟩
  obtain ⟨a,ha⟩ := probe Z hw
  have hv (p : disk F →ₐ[F.K] F.K) :
      (((F.eval p).ball Z) : F.K) = c * p X := by
    change Ban.eval p W = _
    simp [W]
  let p : disk F →ₐ[F.K] F.K := TateAlg.eval _ (fun _ => (x:F.K) / c)
    (fun _ => .of_norm_le_one (by rw [norm_div]; exact (div_le_one cp).mpr (xr.trans rc).le))
  have ex : (F.eval p).ball Z = x := by
    refine Subtype.ext ((hv p).trans ?_)
    simp only [p,X,TateAlg.eval_X]
    exact mul_div_cancel₀ _ (norm_pos_iff.mp cp)
  have px : ‖p X‖ = ‖x‖ / ‖c‖ := by
    simp only [p,X,TateAlg.eval_X,norm_div]; rfl

  have wp : WPSHOn {z | z X ∈ Set.Icc (‖y‖ / ‖c‖) (‖r‖ / ‖c‖)}
      (fun z => -clip t (u (a.strings z))) := by
    refine (hu.flat_curve hb (IsCurve.disk _) a t).mono (fun z hz => ?_)
    apply mem_inner_of_finite (AlgHom.id ..) (.of_surjective _ Function.surjective_id)
    rintro ⟨⟩
    exact hz.2.trans_lt ((div_lt_one cp).mpr rc)
  have affine {a : ℝ} (ha : 0 < a) :
      ε + d * Real.log ‖c‖ + d * Real.log (a / ‖c‖) = ε + d * Real.log a := by
    rw [Real.log_div ha.ne' cp.ne']; ring
  have hz := wp.annulus (div_pos hy cp) ⟨_,norm_div (y:F.K) c⟩ ⟨_,norm_div r c⟩
    (c:=ε+d*Real.log ‖c‖) (d:=d) (by
      intro z h
      rcases h with h|h
      · rw [h,affine hy,eq,ha]
        refine le_trans (b := -m) (neg_le_neg ((le_clip (hn' _)).mpr
          ⟨le_max_right ..,hm _ ?_⟩)) (by linarith only [hε])
        change ‖(((F.eval z).ball Z) : F.K)‖ = _
        rw [hv,norm_mul,h,mul_div_cancel₀ _ cp.ne']
      · rw [h,affine (hx'.trans xr)]
        refine le_trans (neg_nonpos.mpr ((le_clip (hn' _)).mpr
          ⟨le_max_left ..,hn _⟩)) out)
    p (by rw [px]; exact ⟨div_le_div_of_nonneg_right hyx cp.le, div_le_div_of_nonneg_right xr.le cp.le⟩)
  rw [ha,ex,px,affine hx'] at hz
  rw [show -Real.log ‖x‖ / -Real.log ‖y‖ * m = -(d * Real.log ‖x‖) by unfold d; ring]
  linarith only [hz]

variable {T : Trait S} {N : Precision S} {D : Setting R}
variable {f : Fan S} {e : Season f F}

private lemma probe (f : Fan S) (x : C.Framed) (q : Cable S F)
    (Z : (F.perf (disk F)).ball) (hz : ‖Z‖ < 1) :
    ∃ a : C.duo.FlatArc (disk F), ∀ p, a.strings p = twice x.strings
      (ply x (pinch f ((F.eval p).ball Z) q)).strings := by
  obtain ⟨d,hd,hd'⟩ := exists_between hz
  have dpos := (norm_nonneg _).trans_lt hd
  obtain ⟨y,hy⟩ := flat_pinch f x q Z (neg_pos.mpr (Real.log_neg dpos hd'))
    (by rw [neg_neg,Real.exp_log dpos]; exact hd.le)
  obtain ⟨a,ha⟩ := flat_twice (.const x) y
  exact ⟨a,fun p => by rw [ha,FlatArc.strings_const,FlatArc.strings,hy]⟩

lemma stretch_le_iff {x y : unitBall F.K} (hx : x ≠ 0) (hy : y ≠ 0) :
    stretch e x ≤ stretch e y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [stretch,stretch,mul_le_mul_iff_right₀ f.W_pos,neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

private def base (e : Season f F) := f.sprout e.t ^ e.n

private def rod (e : Season f F) (x : e.C.Framed) (q : Cable S F)
    (z : unitBall F.K) : e.Pair :=
  twice x.strings (ply x (pinch f z q)).strings

private lemma base_ne (h : e.Active T N) : base e ≠ 0 :=
  pow_ne_zero _ (sprout_ne h)

lemma stretch_pow (z : unitBall F.K) (n : ℕ) :
    stretch e (z^n) = n * stretch e z := by
  rw [stretch,stretch,norm_pow,Real.log_pow]; ring

private lemma base_len (h : e.Active T N) : stretch e (base e) = e.start := by
  rw [base,stretch_pow,stretch_sprout h]; rfl

private def rig (e : Season f F) (x : e.C.Framed) (q : Cable S F)
    (a : unitBall F.K) : Cradle e := ⟨x,pinch f a q⟩

variable (x : e.C.Framed) (q : Cable S F)

private lemma rig_site (a) :
    (rig e x q a).site = rod e x q (base e * a) := by
  have g : scale e (pinch f a q) = pinch f (base e * a) q := by
    funext r
    rw [scale,pinch,pinch,← mul_assoc,← map_mul,mul_pow,base,pow_right_comm]
    rfl
  change twice _ (ply x (scale e (pinch f a q))).strings = _
  rw [g]; rfl

private def pinned {a l : unitBall F.K} (h : a * l = f.sprout e.t)
    (hp : ‖l‖ = 1 ∨ ∃ r, ‖zeroeth q r‖ = 1) :
    Pin e (rig e x q a).vec :=
  ⟨a,l,zeroeth q,h,fun _ => (zeroeth_pinch ..).symm,hp⟩

lemma short_eq (h : e.Active T N) (a : Cradle e) (p : Pin e a.vec) :
    e.shortfall a.site = stretch e p.u :=
  p.loss h a.x a.q

variable {x q}

lemma recedes (P : Dome D f) (d : D.Stone) (h : e.Active T N) (hc : BoxReady e.C)
    (radial : ∀ (a a' : Cradle e) (p : Pin e a.vec) (p' : Pin e a'.vec),
      a.x = a'.x → p.v = p'.v →
      e.radius / 4 ≤ stretch e p.u → e.radius / 4 ≤ stretch e p'.u →
      P.survey e d a.site = P.survey e d a'.site)
    {b : ℝ} (hb : 0 ≤ b) {w u} (hu : e.C.duo.Wavy b w u)
    (hn : ∀ x, 0 ≤ u x) :
    P.Recedes e d u := by
  intro s hs
  obtain ⟨x,hx⟩ := exists_x (mate s false)
  obtain ⟨a,l,q,dial,piv,sat⟩ :=
    normalized h hc x (y := mate s true) (by rw [hx]; exact hs)
  have es : (rig e x q a).site = s :=
    (congr (congrArg twice hx) sat).trans (twice_mate _)
  rw [← es]
  let p := pinned x q dial piv
  have loss : e.shortfall (rig e x q a).site = stretch e l := short_eq h _ p
  intro high m hall
  rw [loss] at high ⊢
  have pv : ∃ r, ‖zeroeth q r‖ = 1 := piv.resolve_left (fun el => by
    simp [stretch,el] at high
    linarith only [high,h.radius_pos])

  obtain ⟨z,hz⟩ := ball_root (f.sprout e.t) (show 0 < 4 by decide)
  have pn : z ≠ 0 := by
    rintro rfl; exact sprout_ne h (by simp [← hz])
  let y := base e * z^3
  have py : y ≠ 0 := mul_ne_zero (base_ne h) (pow_ne_zero _ pn)
  have ly : stretch e y = e.finish - e.radius / 4 := by
    have hz' := stretch_sprout h
    rw [← hz,stretch_pow] at hz'
    rw [stretch_mul py,stretch_pow,base_len h,Season.finish]
    push_cast at hz' ⊢; linarith only [hz']
  have pa : base e * a ≠ 0 := mul_ne_zero (base_ne h) (p.a_ne h)
  have la : stretch e (base e * a) = e.finish - stretch e l := by
    have eq : stretch e a + stretch e l = _ := p.stretches h
    rw [stretch_mul pa,base_len h,Season.finish,← eq]
    ring
  rw [← ly,← la,stretch,stretch,mul_div_mul_left _ _ f.W_pos.ne',rig_site]
  refine compare hb hu hn (rod e x q) (probe f x q) _ _ (norm_pos_iff.mpr py)
    ((stretch_le_iff (e:=e) pa py).mp ?_) ?_ m ?_
  · rw [la,ly]; linarith only [high,h.radius_pos]
  · refine ((base e * a).2).lt_of_ne (fun k => ?_)
    change ‖base e * a‖ = 1 at k
    have eq : stretch e (base e * a) = 0 := by simp [stretch,k]
    rw [stretch_mul pa,base_len h] at eq
    linarith only [eq,h.start_pos,stretch_nonneg (e:=e) a]

  intro y' ey'
  obtain ⟨a',ha⟩ := ball_dvd (x := base e) (y := y') (by
    rw [ey']
    dsimp only [y]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitBall.norm_le_one _))
  subst y'
  have py' : base e * a' ≠ 0 := by rw [← norm_ne_zero_iff,ey']; exact norm_ne_zero_iff.mpr py
  have ly' : stretch e (base e * a') = e.finish - e.radius / 4 := by
    rw [← ly]; simp [stretch,ey']
  rw [stretch_mul py',base_len h,Season.finish] at ly'
  obtain ⟨l',hd⟩ := ball_dvd ((stretch_le_iff (e:=e)
    (mul_ne_zero_iff.mp py').2 (sprout_ne h)).mp (by rw [stretch_sprout h]; linarith only [ly',h.radius_pos]))
  let p' := pinned x q hd.symm (Or.inr pv)
  have low : stretch e p'.u = e.radius/4 := by
    have eq : stretch e a' + _ = _ := p'.stretches h
    linarith only [eq,ly']
  rw [← rig_site]
  have highp : e.radius/4 ≤ stretch e p.u :=
    show e.radius/4 ≤ stretch e l by linarith only [high,h.radius_pos]
  refine hall _ (Cradle.here (rig e x q a') h) ?_ ((short_eq h _ p').trans low)
  apply radial _ _ p' p _ _ low.ge highp
  · exact (show _ = x from rfl).trans rfl
  · exact (show _ = zeroeth q from rfl).trans rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
