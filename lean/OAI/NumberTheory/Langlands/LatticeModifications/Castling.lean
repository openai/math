module

public import OAI.NumberTheory.Langlands.LatticeModifications.Castel
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.MintPlane
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.FuelTheory
public import OAI.NumberTheory.Langlands.LatticeModifications.Linked
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
import OAI.NumberTheory.Langlands.Harness

@[expose] public noncomputable section

/-!
## Timing

Timing inequalities to certify a castel.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
open Real Digit Fr BankSpec

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
    {t : S.clock.Color}

local notation "P" => q.profile s

structure Timing (q : l.Quake) (t : S.clock.Color) (j : (q.profile s).Panel)
    (d : (q.profile s).BoxIdx → ℝ) (lo hi : ℝ) : Prop where
  order : Ordered p q.shape s t
  nat : Profile.Native p.val d
  pos : 0 < lo
  bound : lo ≤ hi
  all (w : q.shape.Horizon s ((q.profile s).payor j)) (e) :
    lo * exp (-(q.shape.slab p s t w).start) ≤ d e
  leap (i : (q.profile s).Leg) : j = .inl i →
    hi * exp (-S.clock.extraTime t (q.StrutPanel j) false) ≤ d (.inl i.castSucc)

namespace Timing
variable {j : (q.profile s).Panel} {d : (q.profile s).BoxIdx → ℝ} {lo hi : ℝ}
  (h : q.Timing t j d lo hi)

include h

lemma ready (side : Bool) : Cursor.Ready (q.arr s) p (striker t (q.StrutPanel j) side) :=
  h.order.ready l _

lemma round (b) : (q.shape.round p s t b).Good p :=
  q.shape.good_round (h.ready false) _

lemma zero (hp : (P).payor j = none) (w : q.shape.Horizon s ((P).payor j)) :
    hi * exp (-(q.shape.slab p s t w).start) / p.val ≤ d (.inl 0) := by
  obtain ⟨i,e⟩ : ∃ i, j = .inl i := by cases j with
    | inl _ => exact ⟨_,rfl⟩
    | inr _ => cases hp
  refine le_trans ?_ ((h.leap i e).trans (h.nat.le_zero _))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.pos.le.trans h.bound)
  rw [← exp_logP p,← exp_sub, exp_le_exp, sub_eq_add_neg, ← neg_add, neg_le_neg_iff]
  have g := q.shape.good_bandSplit p s _ ((P).postIndex j) h.order.1.basic
  exact g.lo_hi.trans <| g.stop.trans <| ((h.round _).contained _).2.trans <|
    add_le_add_left ((h.round _).contained w).1 _

omit h in
private lemma even {n : ℕ} {x y : Fr p (Fin n)} {e} (twin : Twin e x y) :
    Twin e (MGL.contragredient x) (MGL.contragredient y) := by
  apply twin_iff.mpr
  intro k i
  exact twin_iff.mp twin.inv i k

-- Frame agreement
variable (ok : (q.tags s).DepthOK (Fr.ideal p) p.val)
  {x y : (q.tags s).Framed} (box : Tags.Framed.Box (Fr.ideal p) d x y)
include ok box

omit h in
lemma twin (nat : Profile.Native p.val d) (v) (f) :
    Twin (d (.inl v)) (x.latFrame v f) (y.latFrame v f) :=
  (Gauge.congr_iff_twin ..).mp (box.latFrame ok nat v) f

omit h in
lemma mimics (nat : Profile.Native p.val d) {b} (desk : (P).Desk b) {e} (l : ∀ i, e ≤ d i) :
    Mimics e (x.bank desk) (y.bank desk) := by
  intro m f
  cases b with
  | none =>
    cases m
    · exact (twin ok box nat _ _).mono (l _)
    · exact even ((twin ok box nat _ _).mono (l _))
  | some i =>
    cases desk
    · exact Twin.refl _
    · have n := (Gauge.congr_iff_twin ..).mp (box.auxFrame i) ()
      exact even (n.mono (l _))

lemma pred : Mimics (hi * exp (-S.clock.extraTime t (q.StrutPanel j) false))
      (x.bank ((P).pred j)) (y.bank ((P).pred j)) := by
  cases j with
  | inl i =>
    intro m f
    have n := (twin ok box h.nat i.castSucc f).mono (h.leap i rfl)
    cases m
    · exact n
    · exact even n
  | inr _ => exact Mimics.refl _

end Timing
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

/-!
## Castling

Pairing across one band.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
open Real Digit Fr BankSpec

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
    {t : S.clock.Color}

local notation "P" => q.profile s

local notation "O" => unitBall (Tilt p (Cp p))

/-- A particular displacement at one panel factoring the perturbation. -/
structure Stroke (x y : (q.tags s).Framed) (j : (P).Panel) where
  α : O
  v : ((P).step j).UpperIdx → O
  ne : α ≠ 0
  prim : ∃ a, IsUnit (v a)
  diff : y.data.before j =
    x.data.before j * ((P).step j).upper
      (fun a => WittVector.teichmuller p (α * v a))

variable {j : (q.profile s).Panel} {x y : (q.tags s).Framed}
    {d : (q.profile s).BoxIdx → ℝ} {lo hi : ℝ}

def Stroke.cost (s : Stroke x y j) : ℝ := - Real.log ‖s.α‖

lemma rank_one (j : (P).Panel) : ((P).step j).rank = 1 := by
  cases j with
  | inl i =>
    change (((q.arr s).profile.word.get i).rank = _)
    rw [Arrangement.word_get, Arrangement.rank_one]
  | inr i => rfl

private lemma ref [HaveRep] {a b : MGL S.n (Adele F)} {g : Offset S.n F}
    (hoff : b = a * Offset.adel g) (f) :
    (q.mount x a).ref f = (q.mount y b).ref f := by
  cases f with
  | none =>
    change S.Wp p a = S.Wp p b
    apply S.Wp_congr _ S.rep.split
    intro i
    have : MGL.eval i.val.toPlace (Offset.adel g) = 1 := rfl
    rw [hoff,map_mul,this,mul_one]
  | some _ => rfl

lemma Stroke.couple [HaveBridge] [HaveRep] (cl : CastelLaw) (res : ∀ i, q.tag i = Tag.residual ..)
    (st : Stroke x y j) (h : q.Timing t j d lo hi)
    (box : Tags.Framed.Box (ideal p) d x y)
    {a b : MGL S.n (Adele F)} {g : Offset S.n F}
    (hoff : b = a * Offset.adel g)
    {v' : ((P).step j).UpperIdx → O} {m}
    (approx : ∀ k, ‖st.v k - v' k‖ ≤ exp (-(lo * exp (-S.clock.extraTime t (q.StrutPanel j) false))))
    (ex : (P).Extrudes j v' m) :
    (q.mount x a).Coupling (q.mount y b) t ((P).payor j) ((P).postIndex j)
      (x.bank ((P).pred j))
      (x.bank ((P).struck j) * ((P).shot j).includeFrame m)
      st.cost lo hi := by
  have ok : (q.tags s).DepthOK (ideal p) p.val := Tags.witt_depthOK ..
  apply cl q x y a b t j st.α st.v v' m lo hi
  exact {
    split := l.integral_splitBasis _
    rank := rank_one _
    residual := res
    ref := ref hoff _
    basic := h.order.1.basic
    cover := (h.round _).cover
    ready := h.ready
    pos := h.pos
    higher := h.bound
    twin_start := fun hp w f => (Timing.twin ok box h.nat _ _).mono (h.zero hp w)
    matches_desk := fun w => (Timing.mimics ok box h.nat _ (h.all w)).matches'
    twin_pred := h.pred ok box
    diff := st.diff
    ne := st.ne
    prim := st.prim
    approx := approx
    extrudes := ex
  }

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

/-!
## Bridge

Pair ceremony applied to playing coupons.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
open Quake Marks Crochet Real Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    (h : Neutral l.perm (a.profile false).word)
    {x y : ((l.dawn a).tags false).Framed}
    {d : (a.profile false).BoxIdx → ℝ}
    {lo hi r : ℝ} {D b : ℕ} {sig : (twin a).Song b} {fee : (twin a).Atom → ℝ}

local notation "q" => l.dawn a
local notation "S₁" => a.one false h

abbrev atDawn (x : ((l.dawn a).tags false).Framed) :
    (Scene.residual (S₁) l.field).Framed := fun _ => x

lemma dawn_ok : ((l.dawn a).tags false).DepthOK (Fr.ideal p) p.val :=
  Tags.witt_depthOK ..

lemma readyDawn (t) : ReadyTags (Scene.residual (S₁) l.field) t := by
  intro
  dsimp [Scene.residual,Tag.residual]
  rw [sub_self]
  exact zero_mem _

lemma plays (u : Played (twin a) D (first a) (atDawn h x) sig fee r)
    (hl : lo ∈ Set.Icc 0 r)
    (nat : Profile.Native p.val d)
    (box : Tags.Framed.Box (Fr.ideal p) d x y)
    (high : ∀ i, lo ≤ d i) (b) :
    (twin a).Receives D (first a) ((q).mount y b) lo sig fee := by
  intro k w
  erw [Plate.frame_eq_bank]
  refine (u lo hl (readyDawn h lo) k w).of_matches ?_
  exact (((q).presents_mount y b).matches_bank lo _).trans
    (Timing.mimics dawn_ok box nat _ high).matches'.symm

variable [HaveBridge] [HaveRep]

lemma duet (cl : CastelLaw)
    {t : S.clock.Color} {j : (a.profile false).Panel}
    (st : Stroke x y j)
    (u : PlayedPair D (atDawn h x) sig fee r j st.v)
    (time : (q).Timing t (s:=false) j d lo hi)
    (box : Tags.Framed.Box (Fr.ideal p) d x y)
    (hl : lo ≤ r)
    (height : lo * exp (-S.clock.extraTime t ((q).StrutPanel (s:=false) j) false) ≤ r)
    {k b : MGL S.n (Adele F)} {g : Offset S.n F}
    (hoff : b = k * Offset.adel g) :
    Duet D ((q).mount x k) ((q).mount y b) t (buckleEquiv a j) lo hi st.cost sig fee := by
  obtain ⟨v,m,e,ex,g⟩ := u.shot
  have d : lo ∈ Set.Icc 0 r := ⟨time.pos.le, hl⟩
  refine ⟨_,_,st.couple cl (fun _ => rfl) time box hoff (fun i => ?_) ex,
    u.pred lo d (readyDawn h lo),g lo d (readyDawn h lo)⟩
  rw [norm_sub_rev]
  exact (e i).trans (exp_le_exp.mpr (neg_le_neg height))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

/-!
## Needle

Timing at high velocity depth.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
open Real Digit Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
    {t : S.clock.Color}

local notation "P" => q.profile s

variable {w : S.clock.Panel → ℝ}

def limit (t : S.clock.Color) (w : S.clock.Panel → ℝ) (B D : ℝ) (i) :=
  exp (S.clock.extraTime t i true) * ((D+B) * w i)

structure Needle (q : l.Quake) (s : Bool) (t : S.clock.Color) (w : S.clock.Panel → ℝ)
    (B K D : ℝ) : Prop where
  floor (k) : K ≤ (q.arr s).boxSpeed p w k * (D-1)
  timing (j : (q.profile s).Panel) (e : ℝ) :
    0 < e → e ≤ K →
    q.Timing t j (fun k => (q.arr s).boxSpeed p w k * (D-1))
      e (limit t w B D (q.StrutPanel j) + e)

private lemma ramp {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ D in atTop, a*D+c ≤ b*(D-1) := by
  filter_upwards [eventually_ge_atTop ((c+b)/(b-a))] with D hd
  rw [div_le_iff₀ (sub_pos.mpr h)] at hd
  linarith

variable (ord : Ordered p q.shape s t)
  (span : S.clock.Spans p (q.arr s).order t w)
  (B K : ℝ)

include span in
private lemma eventually_leap (i : (P).Leg) :
    ∀ᶠ D in atTop,
    let j := q.StrutPanel (s:=s) (.inl i)
    (limit t w B D j + K) * exp (-S.clock.extraTime t j false)
      ≤ (q.arr s).boxSpeed p w (.inl i.castSucc) * (D-1) := by
  let j := q.StrutPanel (s:=s) (.inl i)
  have r : S.clock.reach t w j < (q.arr s).boxSpeed p w (.inl i.castSucc) :=
    Arrangement.reaches_prev span _
  filter_upwards [ramp r ((limit t w B 0 j + K) * exp (-S.clock.extraTime t j false))] with D hd
  refine le_of_eq_of_le ?_ hd
  change (limit t w B D j + K) * exp (-S.clock.extraTime t j false) = _
  simp only [limit, ClockData.reach, sub_eq_add_neg, exp_add]
  ring

include ord span in
lemma eventually_needle :
    ∀ᶠ D in atTop, q.Needle s t w B K D := by
  have f := (q.arr s).boxSpeed_fast p.property.pos span.native
  have hr : ∀ᶠ D in atTop, ∀ (j : (P).Panel) (w' : q.shape.Horizon s ((P).payor j)) k,
      K * exp (-(q.shape.slab p s t w').start) ≤ (q.arr s).boxSpeed p w k * (D-1) := by
    simp_rw [eventually_all]
    intro j w' k
    simpa only [zero_mul,zero_add] using ramp (f.pos k) (K * exp (-(q.shape.slab p s t w').start))
  have floor : ∀ᶠ D in atTop, ∀ k, K ≤ (q.arr s).boxSpeed p w k * (D-1) := by
    rw [eventually_all]
    intro k
    simpa only [zero_mul,zero_add] using ramp (f.pos k) K
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (-B), hr,
    eventually_all.mpr (eventually_leap span B K), floor] with D hd hb hr hj floor
  refine ⟨floor,?_⟩
  intro j e he ek
  exact {
    order := ord
    nat := (f.scale (sub_pos.mpr hd)).toNative
    pos := he
    bound := le_add_of_nonneg_left (mul_nonneg (exp_pos _).le <|
      mul_nonneg (by linarith only [hb]) (span.native.pos _).le)
    all := fun w' i => (mul_le_mul_of_nonneg_right ek (exp_pos _).le).trans (hr j w' i)
    leap := fun i eq => by
      subst j
      exact (mul_le_mul_of_nonneg_right (add_le_add_right ek _) (exp_pos _).le).trans (hj i)
  }

lemma Timing.scale {j : (P).Panel} {d lo hi} (h : q.Timing t j d lo hi)
    {u : ℝ} (hu : 0 < u) :
    q.Timing t j (fun k => d k * u) (u * lo) (u * hi) where
  order := h.order
  nat := ⟨fun i => mul_pos (h.nat.pos i) hu,
    fun i => mul_le_mul_of_nonneg_right (h.nat.leg i) hu.le,
    (mul_le_mul_of_nonneg_right h.nat.cut hu.le).trans_eq (mul_assoc ..)⟩
  pos := mul_pos hu h.pos
  bound := mul_le_mul_of_nonneg_left h.bound hu.le
  all w' i := by rw [mul_assoc, mul_comm u]; exact mul_le_mul_of_nonneg_right (h.all w' i) hu.le
  leap i e := by rw [mul_assoc, mul_comm u]; exact mul_le_mul_of_nonneg_right (h.leap i e) hu.le

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

/-!
## Duplex

Band receipts in the program's units.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall FieldSetup Scope Quake Real

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

open Marks Crochet

abbrev DayFrame (l : S.Scope p) (a : S.QuakeShape) := ((l.dawn a).tags false).Framed

def pitchBand (p : Nat.Primes) (a : S.QuakeShape) (w : S.clock.Panel → ℝ) (D ρ : ℝ) :=
  fun k => (a.arr false).boxSpeed p w k * (D-1) * ρ

def frequency {a : S.QuakeShape}
    (w : S.clock.Panel → ℝ) (D : ℝ) (z : (a.profile false).Panel → ℝ)
    (j : (a.profile false).Panel) :=
  w ((a.arr false).panelEquiv j) * (D + z j)

structure Duplex (w : S.clock.Panel → ℝ) (D ρ : ℝ)
    (x y : DayFrame l a) (z : (a.profile false).Panel → ℝ) where
  native : Profile.Native p.val (pitchBand p a w D ρ)
  box : Tags.Framed.Box (Fr.ideal p) (pitchBand p a w D ρ) x y
  pos : 0 < ρ
  st (j) : Stroke (q:=l.dawn a) (s:=false) x y j
  cost (j) : (st j).cost = ρ * frequency w D z j
  little (j) : z j ∈ Set.Icc (-1) 1

namespace Duplex

variable {w : S.clock.Panel → ℝ} {D ρ : ℝ}
    {x y : DayFrame l a} {z : (a.profile false).Panel → ℝ}
    (u : Duplex w D ρ x y z)

include u in
lemma contact :
    (l.dawn a).Contact w ((D-1)*ρ) x.string y.string := by
  have c := u.box.string dawn_ok u.native
  unfold pitchBand at c
  simp_rw [mul_assoc] at c
  exact c

variable {t : S.clock.Color} {B K : ℝ}

structure Train (t : S.clock.Color) (M : ℝ) : Prop where
  big : 1 ≤ M
  high (i) : exp (-S.clock.extraTime t i false) ≤ M

structure Ready (u : Duplex w D ρ x y z) (t : S.clock.Color) (B K M e r : ℝ) : Prop where
  needle : (l.dawn a).Needle false t w B K D
  small : e ∈ Set.Ioc 0 K
  angle : ρ*(M*e) ≤ r
  train : Train t M

variable (h : Neutral l.perm (a.profile false).word)
    {M e r : ℝ} {u}
    {N b : ℕ} {sig : (twin a).Song b} {fee : (twin a).Atom → ℝ}
    (v : u.Ready t B K M e r)

include v

private lemma head : ρ * e ∈ Set.Icc 0 r :=
  ⟨(mul_pos u.pos v.small.1).le,
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left v.small.1.le v.train.big) u.pos.le).trans v.angle⟩

lemma usual {day : DayFrame l a} (alt : day = x ∨ day = y)
    (pays : Played (twin a) N (first a) (atDawn h x) sig fee r) (k) :
    (twin a).Receives N (first a) ((l.dawn a).mount day k) (ρ*e) sig fee := by
  refine plays h pays (head v) u.native ?_ ?_ k
  · rcases alt with rfl|rfl
    · exact ⟨⟨fun _ => .refl .., .refl ..⟩, .refl ..⟩
    · exact u.box
  · intro i
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (v.small.2.trans (v.needle.floor i)) u.pos.le

lemma duo [HaveRep] [HaveBridge]
    (cl : CastelLaw)
    (j : (a.profile false).Panel)
    (pays : PlayedPair N (atDawn h x) sig fee r j (u.st j).v)
    {k b} {g} (hoff : b = k * Offset.adel g) :
    Duet N ((l.dawn a).mount x k) ((l.dawn a).mount y b) t (buckleEquiv a j)
      (ρ*e) (ρ*(limit t w B D ((a.arr false).panelEquiv j) + e))
      (ρ * frequency w D z j) sig fee := by
  have eq : (a.arr false).panelEquiv j = (l.dawn a).StrutPanel (s:=false) j := by
    cases j <;> rfl
  rw [← u.cost,eq]
  refine duet h cl _ pays ((v.needle.timing j e v.small.1 v.small.2).scale u.pos)
    u.box (head v).2 ?_ hoff
  rw [mul_assoc,mul_comm e]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (v.train.high _) v.small.1.le) u.pos.le).trans v.angle

end Duplex
end OAI.NumberTheory.Langlands.LatticeModifications.Link
