module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarSurvey

/-!
# Deep transverse motions in a season

We bundle central frames and satellite shears. A *pair* of fixed
right shear increments acts on these data (both strings can move
independently while we keep control of the new satellite cable over
the new central frame). This will also be used for moving button disks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene Filter

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {f : Fan S}

variable {T : Trait S} {N : Precision S}

/-- Cable representation for a pair. -/
structure Cradle (e : Season f F) where
  x : e.C.Framed
  q : Cable S F

variable {e : Season f F}

namespace Cradle

def vec (a : Cradle e) := zeroeth a.q

def second (a : Cradle e) := sat e a.x a.q

def site (a : Cradle e) : e.Pair :=
  twice a.x.strings a.second.strings

lemma here (a : Cradle e) (h : e.Active T N) : a.site ∈ e.here :=
  sat_fits h _ _

end Cradle

lemma sat_sat (h : e.Active T N) (x : e.C.Framed) (q q') :
    sat e (sat e x q) q' = sat e x (q+q') := by
  have eq : scale e (q+q') = scale e q + scale e q' := funext fun _ => mul_add ..
  rw [sat,sat,sat,eq]
  exact slide_slide (Tune.ofFramed x) (gate_native h) (swell_scale h q) (swell_scale h q')

structure Twist (S : Shape R) (F : FieldOver R.toGround) where
  front : Cable S F
  back : Cable S F

namespace Twist

variable (j : Twist S F) (a : Cradle e)

def change : Cable S F := j.back - j.front

def go : Cradle e := ⟨sat e a.x j.front, a.q + j.change⟩

lemma second (h : e.Active T N) :
    (j.go a).second = sat e a.second j.back := by
  change sat e (sat _ _ _) (_ + _) = sat e (sat _ _ _) _
  rw [sat_sat h,sat_sat h]
  congr 1
  unfold change
  abel

lemma vec :
    (j.go a).vec = a.vec + zeroeth j.change :=
  funext fun _ => map_add _ _ _

structure Tracks (e : Season f F) (t : ℝ) : Prop where
  near_front : Swell F.osc (.const t) (scale e j.front)
  near_back : Swell F.osc (.const t) (scale e j.back)

variable {t : ℝ} {j} (ht : j.Tracks e t)
include ht

lemma Tracks.near (ht' : 0 < t) :
    Tune.Near (.const t) (Tune.ofFramed a.x) (Tune.ofFramed (j.go a).x) :=
  slide_near _ (.const ht') ht.near_front

lemma Tracks.both (h : e.Active T N) (ht' : 0 < t) :
    (j.go a).site ∈ e.C.duo.ball a.site t := by
  rw [duo_ball,Cradle.site,Cradle.site,second _ _ h]
  intro b; cases b
  · exact (ht.near a ht').strings (.const ht')
  · exact (slide_near (Tune.ofFramed _) (.const ht') ht.near_back).strings (.const ht')

lemma Tracks.vec (h : e.Active T N) (ht' : gate e ≤ .const (t/2)) (r) :
    ‖a.vec r - (j.go a).vec r‖ ≤ Real.exp (-(t/2)) := by
  rw [Twist.vec, Pi.add_apply, sub_add_cancel_left, norm_neg]
  have : scale e j.change r ∈ F.osc.bracket ((gate e).rung r + t/2) := by
    have : (gate e).rung r ≤ t/2 := ht' _ _
    refine F.osc.bracket_anti (show (gate e).rung r + t/2 ≤ t by linarith) ?_
    rw [scale,change,Pi.sub_apply,mul_sub]
    exact sub_mem (ht.near_back r) (ht.near_front r)
  have := Contact.depth_digits.mp ((Contact.teich_mul_depth (norm_tick h r)).mp this) 0
  rw [WittVector.digit_zero_eq] at this
  exact this

end Twist

lemma exists_step (h : e.Active T N) (hc : BoxReady e.C)
    {t : ℝ} (ht : 0 < t) (hle : gate e ≤ .const t)
    (x : e.C.Framed) {y} (hy : y ∈ e.C.ball x.strings t) :
    ∃ q, Swell F.osc (.const t) (scale e q) ∧
      (sat e x q).strings = y := by
  obtain ⟨z,hz,rfl⟩ := exists_ply hc (.const ht) x hy
  choose q hq using fun r => Contact.teich_dvd (norm_tick h r) (hz.mono hle r)
  obtain rfl : z = scale e q := funext hq
  exact ⟨q,hz,rfl⟩

lemma exists_twist (h : e.Active T N) (hc : BoxReady e.C)
    {t : ℝ} (ht : 0 < t) (hle : gate e ≤ .const t)
    (a : Cradle e) {b} (hb : b ∈ e.C.duo.ball a.site t) :
    ∃ j : Twist S F, j.Tracks e t ∧ (j.go a).site = b := by
  obtain ⟨u,hu,eu⟩ := exists_step h hc ht hle a.x (duo_ball.mp hb false)
  obtain ⟨v,hv,ev⟩ := exists_step h hc ht hle a.second (duo_ball.mp hb true)
  refine ⟨⟨u,v⟩,⟨hu,hv⟩,?_⟩
  rw [Cradle.site, Twist.second _ _ h]
  exact (congr (congrArg twice eu) ev).trans (twice_mate _)

lemma large_enough (d : S.Depths) : ∀ᶠ t : ℝ in atTop, d ≤ .const t := by
  change ∀ᶠ t : ℝ in atTop, ∀ i j, d i j ≤ t
  simp only [eventually_all, eventually_ge_atTop, implies_true]

lemma exists_x {C : Scene S F} (z : C.Strings) : ∃ x : C.Framed, x.strings = z := by
  choose x hx using fun i => Tags.Framed.string_surjective (z i)
  exact ⟨x,funext hx⟩

lemma exists_cradle (h : e.Active T N) (hc : BoxReady e.C)
    {b} (hb : b ∈ e.here) : ∃ a : Cradle e, a.site = b := by
  obtain ⟨x,hx⟩ := exists_x (mate b false)
  obtain ⟨q,hq⟩ := exists_sat h hc x (y:=mate b true) (by rw [hx]; exact hb)
  exact ⟨⟨x,q⟩,(congr (congrArg twice hx) hq).trans (twice_mate _)⟩

lemma shortfall_eq {t : ℝ} (ht : f.depths e.finish ≤ .const t) {a b : e.Pair}
    (hb : b ∈ e.C.duo.ball a t) : e.shortfall b = e.shortfall a := by
  apply congrArg sInf
  apply Set.ext
  intro s
  simp only [Set.mem_ofPred, Season.inband]
  rw [and_congr_right_iff]
  intro hs
  apply and_congr Iff.rfl
  have step i : f.Link e.C (e.finish - s) (mate a i) (mate b i) :=
    Near.mono (duo_ball.mp hb i) ((f.depths_mono (sub_le_self e.finish hs)).trans ht)
  exact ⟨fun p => (step _).trans (p.trans (step _).symm),
    fun p => (step _).symm.trans (p.trans (step _))⟩

lemma tune_smul_near {C : Scene S F} {d : S.Depths} {x y : C.Framed}
    (h : Tune.Near d (Tune.ofFramed x) (Tune.ofFramed y)) (g : R.JAll) :
    Tune.Near d (Tune.ofFramed (g • x)) (Tune.ofFramed (g • y)) :=
  ⟨h.data,fun i => Gauge.Congr.mul (.refl ..) (h.close i)⟩

lemma ply_smul {C : Scene S F} {d : S.Depths} (hd : d.Native)
    (g : R.JAll) (x : C.Framed) {z} (hz : Swell F.osc d z) :
    ply (g • x) z = g • ply x z := by
  have m (y : C.Framed) :
      Tune.Near d (Tune.ofFramed y) (Tune.ofFramed (ply y z)) :=
    slide_near _ hd hz
  exact ((m (g • x)).symm.trans (tune_smul_near (m x) g)).ext hd
    ((slide_data _ hd hz).trans (slide_data (Tune.ofFramed x) hd hz).symm)

lemma sat_smul (h : e.Active T N) (g : R.JAll) (x : e.C.Framed) (q) :
    sat e (g • x) q = g • sat e x q :=
  ply_smul (gate_native h) g x (swell_scale h q)

instance : SMul R.JAll (Cradle e) :=
  ⟨fun g a => ⟨g • a.x, a.q⟩⟩

open Duo in
lemma Cradle.smul_site (a : Cradle e) (h : e.Active T N) (g : R.JAll) :
    (g • a).site = g • a.site := by
  change twice (g • a.x).strings (sat e (g • a.x) a.q).strings = _
  rw [sat_smul h,Framed.strings_smul,Framed.strings_smul,← Duo.smul_twice]; rfl

/-- Uniform stationarity on near central frames and near vectors
suffices for the through-depth plateau on pairs. -/
lemma plateau (h : e.Active T N) (hc : BoxReady e.C)
    {Y : Type*} {g : e.Pair → Y} {s : ℝ}
    (hyp : ∀ a b : Cradle e,
      Tune.Near (.const s) (Tune.ofFramed a.x) (Tune.ofFramed b.x) →
      (∀ r, ‖a.vec r - b.vec r‖ ≤ Real.exp (-s)) → g a.site = g b.site) :
    ∃ t, ∀ a ∈ e.here, ∀ b ∈ e.C.duo.ball a t, b ∈ e.here ∧ e.shortfall b = e.shortfall a ∧
      g a = g b := by
  obtain ⟨t,ht,ht',hs,hpos⟩ := ((large_enough (gate e)).and
    ((large_enough (f.depths e.finish)).and
      ((eventually_ge_atTop s).and (eventually_gt_atTop 0)))).exists
  have hm : t ≤ 2*t := by linarith
  have hm' : 0 < 2*t := hpos.trans_le hm
  refine ⟨2*t,?_⟩
  intro a ha b hb
  obtain ⟨a,rfl⟩ := exists_cradle h hc ha
  obtain ⟨j,hj,rfl⟩ := exists_twist h hc hm' (ht.trans (Depths.const_mono hm)) a hb
  refine ⟨Cradle.here _ h,shortfall_eq (ht'.trans (Depths.const_mono hm)) hb,
    hyp _ _ ((hj.near a hm').mono (Depths.const_mono (hs.trans hm))) ?_⟩
  refine fun r => (hj.vec a h ?_ r).trans ?_
  · convert ht using 2; ring
  · apply Real.exp_le_exp.mpr; linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
