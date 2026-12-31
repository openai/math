module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Feast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Triangle.TriangleProof
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-!
## Friction

Comparing the costs before and after recording. Clearance is
the condition that in centered grooves, as soon as the prices
are at the full hit value in a certain chamber, they are held
high by the well. This is where the axial rates can depend on
a weak lower bound against the broad well. With clearance, on
grooves shared with yacht samples:

* the **discount** is preserved;
* the change in nominal apex is a constant plus a fixed linear
  function of displacement depths.

This calculation is at valuation sites (the vertical heights
can then be inserted).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Axle _root_.CategoryTheory Insertion Till

variable {J C I : Type} {R : Roster} {S : Shape R}

namespace Dialect

variable (D : Dialect J C S.Panel I)

def friction (u : ℝ) : ℝ :=
  u * D.d * (D.offset + D.translate (fun _ => -D.D))

lemma friction_cash {u} (c : D.Cashy) (uc : Cash u) : Cash (D.friction u) := by
  unfold friction translate
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (uc.mul (Cash.nat _)).mul (c.offset.add
    ((c.σ.mul c.j).mul (c.a.mul ((Cash.nat _).mul c.D.neg))))

variable (f : Fan S)

lemma friction_eq {u} (p : 0 < u) (b : S.Panel → ℝ)
    {z} (h : ∀ j, z j = b j / f.speed j / u - D.D) :
    u * (D.d * (D.offset + D.translate z)) =
      D.friction u + ∑ j, D.d * D.σ * D.slope f.speed none j * b j := by
  rw [friction, ← mul_assoc u, mul_add,mul_add, add_assoc]
  unfold translate
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [h,D.slope_none]
  field_simp
  ring

variable {A : ValEnv R.k} (δ : R.meadow S.Rung A.R)
  (x : Option S.Panel → I → ℝ)

lemma quote_regular {u} (p : 0 < u) (d0 : 0 ≤ D.D)
    {b} (h : ∀ j, 0 ≤ b j) : (D.quote f u b x).Regular :=
  ⟨fun v => by
    cases v with
    | none => exact le_rfl
    | some j => exact le_min (by positivity) (div_nonneg (div_nonneg (h j) (fan_pos ..).le) p.le)
    , ⟨none,rfl⟩⟩

lemma quote_harmonizes {u} (p : 0 < u)
    {b} (h : ∀ j, ∀ c, sounding A δ j c = min c (b j))
    (cap) :
    (D.quote f u b x).Harmonizes D (D.say f u A δ cap x) := by
  refine ⟨rfl,funext fun j => congrArg (· - D.D) ?_,rfl⟩
  show min (2*D.D) (b j / f.speed j / u) = D.clip f u A δ j / _
  rw [clip,h,← min_div_div_right (mul_pos (fan_pos ..) p).le,
    mul_div_cancel_right₀ _ (mul_pos (fan_pos ..) p).ne']
  congr 1
  ring
end Dialect

namespace Wax

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [LinearOrder I]
    {O : Layer S} {f : Fan S} {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level}
    {D : Dialect J C S.Panel I}
    (v : Wax w h D) (d : Disc O) [Nonempty C]

structure Clearance : Prop where
  ready : v.Ready
  valid : d.Valid
  lit (a : Spin S) (y : S.sailSpace a.A.R) :
    a.A.center a.x.2 = spot (zero S.duo) →
    let s := v.speech d a y
    (∀ j, s.z j ∈ Set.Icc (-1) 1) →
    ∀ b, D.Hit b s.x →
      D.offset + 3*D.unit ≤ s.cap

namespace Clearance

variable [Nonempty J] [Fintype I] [Nonempty I]
  {v d} (c : v.Clearance d) (a : Spin S)
  (foot : a.A.center a.x.2 = spot (zero S.duo))

include c

omit [Nonempty J] [Fintype I] [Nonempty I] in
lemma test (y : S.sailSpace a.A.R) :
    D.Test v.m.F v.m.K (v.speech d a y).x
      (v.m.ready D.T v.P v.u (d.sail w h a y)) :=
  c.ready.clean.test c.ready.law _

include foot

lemma hits (y : S.sailSpace a.A.R) :
    let s := v.speech d a y
    D.Hit (D.bias s.z) s.x → D.offset + 3*D.unit ≤ s.cap :=
  fun hit => c.lit a y foot (D.near_box fun v w =>
    let ⟨i,g⟩ := (c.test a y).bias hit v
    (g w).trans (add_le_add le_rfl (c.ready.clean.thresholds v i))) _ hit


lemma compare
    (alg : IsAlgClosed a.A.K)
    (y : S.sailSpace a.A.R) (e : Bridle (S:=S) y (d.step a))
    {b : S.Panel → ℝ} (b0 : ∀ j, 0 ≤ b j)
    (step : ∀ j r, sounding (S:=S) a.A (d.step a) j r = min r (b j))
    (k : Knot J C D.d) :
    let chord := D.quote f v.u b (v.speech d a y).x
    let α := (v.record d).cost v.u (some (k,none)) a
    let β := (v.record d).cost v.u (some (k,some false)) a
    α - β = v.u * chord.discount D k ∧
      (0 < chord.discount D k →
        α - v.u * chord.apex D k =
          D.friction v.u + ∑ j, D.d * D.σ * D.slope f.speed none j * b j) := by
  intro chord
  let s := v.speech d a y
  have p := c.ready.clean.trial.money
  have fit := c.ready.clean.toFit
  have hy : chord.Harmonizes D s := D.quote_harmonizes f _ _ p step _
  have reg := D.quote_regular f s.x p (by linarith only [fit.depth]) b0
  have test := c.test a y
  have well (hit : D.Hit (chord.tune D) s.x) :=
    c.lit a y foot (hy.z ▸ (reg.ring fit test hit).2) _ hit
  obtain ⟨ab,w⟩ := hy.compare fit reg test well k
  simp only [Record.cost,(c.ready.hears c.valid a alg e).eq,← mul_sub]
  refine ⟨congrArg _ ab,fun pos => (congrArg _ (w pos)).trans ?_⟩

  have hit := Chime.Regular.hit fit test k pos
  apply D.friction_eq f p
  intro j
  have high : min (2*D.D) (b j / f.speed j / v.u) - D.D ≤ 1 :=
    ((reg.ring fit test hit).2 j).2
  refine congrArg (· - D.D) (min_eq_right (le_of_not_ge fun l => ?_))
  rw [min_eq_left l] at high
  linarith only [high, fit.depth]

end Clearance

end Wax

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Mount — Mounting at triangular coordinates

Across a juniper, the triangular draw induces matched samples.
Combine the cost comparison with the readout on yacht tickets.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space Wall Shape _root_.CategoryTheory Canteen
open Triangle Axle

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {f : Fan S} {O : Layer S} {P : Layer S.duo}

structure Disc.Mounted (d : Disc O) (b : Badge S R.home) : Prop where
  base (a : Spin S) :
    O.base.app (d.there a) = (riser (b.low O.level)).app ((half S false).app a.x.2)
  step (a : Spin S) : d.step a = (half S true).app a.x.2

end OAI.NumberTheory.Langlands.LatticeModifications.Link

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Juniper

open AG Space Wall Shape _root_.CategoryTheory
open Link Triangle Axle

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {f : Fan S} {O : Layer S} {P : Layer S.duo}
    {X' : Farm P} {π' : X'.space ⟶ P.space} {b : Badge S R.home}
    {p : O.space.Pt} {p' : P.space.Pt}

section
variable {X : Farm O} {π : X.space ⟶ O.space}
    {j : f.Jib} {view : X.space ⟶ f.yacht}
    (q : Juniper j X X' π π' view b p p')

abbrev shift := j.delta.app q.u
abbrev join := zip S q.z q.shift
abbrev sail := f.toSail.app (f.yachtOpen.ι.app q.u)

abbrev spin : Spin S where
  A := q.a.A
  x := (X'.t.app q.y,q.join)
  hx := q.hy
  norm := q.norm_y

lemma foot_join : q.a.A.center q.join = spot (zero S.duo) := by
  apply to_foot
  intro c
  rw [ValEnv.center,ptMap_point,half_zip]
  cases c
  · exact q.origin
  · exact q.delta

lemma match_join :
    (π' ≫ P.base).app q.y =
      (S.duo.forget le_top).app ((draw b).app q.join) := by
  apply ext_lane
  intro c
  change side c _ = (lane S P.level c).app ((low b P.level).app q.join)
  cases c
  · rw [Triangle.left,half_zip]; exact q.left
  · rw [Triangle.right,half_zip,half_zip]; exact q.right

lemma depth_nonneg (i) : 0 ≤ q.depth i :=
  q.a.A.val_nonneg (mt q.a.A.ι_eq_zero.mp (q.nonzero i))

variable {d : Disc O} (mount : d.Mounted b)
include mount

lemma center_match [IsIso O.forget] (time : π ≫ O.t = X.t) :
    π.app q.a.x = d.there q.spin := by
  apply ((Space.isIso_iff_bijective O.forget).mp inferInstance _).injective
  refine Prod.ext ?_ ?_
  · change (π ≫ O.t).app q.a.x = O.t.app (d.there q.spin)
    rw [time,d.param_]
    exact q.same
  · change (π ≫ O.base).app q.a.x = O.base.app (d.there q.spin)
    rw [mount.base,half_zip]
    exact q.plumb

lemma step_match : d.step q.spin = q.shift := (mount.step q.spin).trans (half_zip ..)

lemma sight [HarnessLaw S] :
    ∃ _ : Bridle q.sail (d.step q.spin),
    ∀ i r, sounding q.a.A (d.step q.spin) i r = min r (q.depth i) := by
  rw [q.step_match mount]
  obtain ⟨z,m⟩ := HarnessLaw.jib j q.a.A q.u q.e
  refine ⟨z,fun i r => ?_⟩
  rw [z.sounding_eq,m,trill.ne _ (q.nonzero i),one_mul]; rfl

end

variable {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {J C I : Type} [LinearOrder J] [Fintype J] [LinearOrder C] [Fintype C] [LinearOrder I]
    {D : Dialect J C S.Panel I} {v : Wax w h D} {m : Banquet w h D}
    (q : Juniper w.jib m.X.farm X' m.X.map π' m.view b p p')
    {d : Disc O} [IsIso O.forget]

omit [Fintype C] [LinearOrder I] in
lemma match_drop (mount : d.Mounted b) :
    m.drop q.a = d.sail w h q.spin q.sail := by
  refine congr_touch (Prod.ext ?_ ?_)
  · change (m.sail.map ≫ (w.sailModel O h).map).app q.a.x = d.there q.spin
    rw [m.sail.over]
    exact q.center_match mount rfl
  · exact congrArg f.toSail.app q.eq_u
where
  congr_touch {X : Space R.k} {G : GD X} {t : Parameter G}
    {A x y hn hn' p p'} (e : x = y) :
    (⟨A,x,hn,p⟩ : t.Touch) = ⟨A,y,hn',p'⟩ := by cases e; rfl


lemma match_prices [Nonempty J] [Nonempty C] [Fintype I] [Nonempty I]
    [HarnessLaw S] (alg : IsAlgClosed q.a.A.K)
    (mount : d.Mounted b) (c : v.Clearance d) {width}
    (menu : m.Ready width v.m v.u) (k : Insertion.Knot J C D.d) :
    let α := (v.record d).cost v.u (some (k,none)) q.spin
    let β := (v.record d).cost v.u (some (k,some false)) q.spin
    q.a.eval (m.ticket k).D = α - β ∧
    (0 < q.a.eval (m.ticket k).D →
      α - q.a.eval (m.ticket k).fee =
        D.friction v.u + ∑ j, D.d * D.σ * D.slope f.speed none j * q.depth j) := by
  obtain ⟨e,g⟩ := q.sight mount
  obtain ⟨disc,wt⟩ := c.compare q.spin q.foot_join alg _ e q.depth_nonneg g k
  obtain ⟨disc',fee⟩ := menu.read k _ _ q.eq_u q.e q.nonzero
  rw [q.match_drop mount] at disc' fee
  rw [disc',fee]
  exact ⟨disc.symm,fun l => wt (pos_of_mul_pos_right l c.ready.clean.trial.money.le)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Juniper
