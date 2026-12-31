module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Ruler

@[expose] public noncomputable section

/-!
## Jump — Triangular readings on Deputizes slides

Split a deputizing frame in two. The left displacement is a
leap from a radio frame, and the angular one a leap from the
left-hand end. Thus in particular the cap radius agrees with the
string-pair distance to the radio.

Per-lane assumptions bundled in LeapLaw.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround}

open AG Space Triangle

attribute [local instance_reducible] Roster.duo

section

local instance : Group (S.atlas ⊤ F.ring) :=
  inferInstanceAs (Group (S.Matrices _))

/-- Constant slide for the radio string; pixel-level perturbations
give leaps. -/
structure LeapLaw (S : Shape R) (F : FieldOver R.toGround) : Prop where
  radio (b : Badge S R.home) :
    ∃ x : Slide S F,
      x.strings = b.coast.radio F ∧
      x.pilot.badge = b ∧
      x.pilot.data = (S.atlas ⊤).map (fromBase F.ring) b.data
  leap {x y : Slide S F} {δ : R.meadow S.Rung F.ring} :
    x.pilot.badge = y.pilot.badge →
    (R.meadow S.Rung).map F.red δ = Axle.zero S →
    y.pilot.data = x.pilot.data * (S.reedRise ⊤).app δ →
    Leap x y δ

/-- Transparent twin badge in both lanes. -/
abbrev target (b : Badge S R.home) : Badge S.duo R.duo.home where
  data i := b.data i.2
  g i := b.g i.2
  mark i := b.mark i.2

abbrev tear (x : Slide S.duo F) (c : Bool) : Slide S F :=
  fun i => x (c,i)

structure Jump (b : Badge S R.home) (F : FieldOver R.toGround) where
  z : R.meadow S.duo.Rung F.ring
  x : Slide S.duo F
  dep : Deputizes (target b) (draw b) x z

namespace Jump

variable {b : Badge S R.home} (j : Jump b F) (H : LeapLaw S F)

abbrev left := tear j.x false
abbrev right := tear j.x true
abbrev δ (c : Bool) := (half S c).app j.z
abbrev spin (s : Spring F) : Spin S := s.read (R:=R.duo) S.duo j.z

lemma badge (c) : (tear j.x c).pilot.badge = b :=
  Badge.ext
    (congrArg (fun d : Badge S.duo R.duo.home => (lane S ⊤ c).app d.data) j.dep.1)
    (funext fun i => congrArg (fun d : Badge S.duo R.duo.home => d.g (c,i)) j.dep.1)

lemma red (c) : (R.meadow S.Rung).map F.red (j.δ c) = Axle.zero S :=
  congrArg (half S c).app j.dep.2.1

lemma plumb : j.left.pilot.data = b.plumb.app (j.δ false) :=
  congrArg (lane S ⊤ false).app j.dep.2.2

include H

lemma inward : ∃ y, Leap y j.left (j.δ false) ∧ y.strings = b.coast.radio F := by
  obtain ⟨y,a,h,d⟩ := H.radio b
  refine ⟨y,H.leap (h.trans (j.badge false).symm) (j.red _) ?_,a⟩
  rw [j.plumb,d]; rfl

lemma across : Leap j.left j.right (j.δ true) := by
  refine H.leap ((j.badge false).trans (j.badge true).symm) (j.red _) ?_
  rw [j.plumb]
  exact congrArg (lane S ⊤ true).app j.dep.2.2

lemma le_radius (s : Spring F) {u t} (p : 0 < t) (e : t ≤ u) :
    t ≤ Spin.radius (j.spin s) u ↔
      (residual S.duo F).Near (.const (t*s.v)) j.x.strings ((target b).coast.radio F) := by
  obtain ⟨y,i,r⟩ := j.inward H
  have n := Depths.Native.const (S:=S) p
  rw [Spin.le_radius,and_iff_right e,Bool.forall_bool]
  change ((∀ k, s.Deep (j.δ false) (outlet (.const t) k) k) ∧
    ∀ k, s.Deep (j.δ true) (outlet (.const t) k) k) ↔ _
  rw [← i.knot s n, ← (j.across H).knot s n]
  have q : s.Along y j.left (.const t) ∧ s.Along j.left j.right (.const t) ↔
      ∀ c, s.Along (tear j.x c) y (.const t) :=
    ⟨fun ⟨a,l⟩ =>
      Bool.forall_bool.mpr ⟨a.symm,(a.trans l).symm⟩,
      fun g => ⟨(g false).symm,(g false).trans (g true).symm⟩⟩
  rw [q]
  simp only [Spring.Along,r]
  exact ⟨fun h k => h k.1 k.2, fun h c k => h (c,k)⟩

end Jump
end

namespace Jump
variable {b : Badge S R.home} (j : Jump b F) (s : Spring F)
    {u g : ℝ}

abbrev cap (u g : ℝ) := g * (Spin.radius (j.spin s) u / u)


variable {J C I : Type} [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]
    [Nonempty C]
    {O : Layer S} [IsIso O.forget] {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {D : Dialect J C S.Panel I}

abbrev say (v : Wax w h D) (g) (y : S.sailSpace F.ring) :=
  v.tone s j.left (j.δ true) y (j.cap s v.u g)

omit [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C] in
lemma speech (v : Wax w h D) (y : S.sailSpace F.ring) :
    v.speech (Disc.wheel O b v.u g) (j.spin s) y = j.say s v g y := by
  let d := Disc.wheel O b v.u g
  have a : d.sail w h (j.spin s) y = s.mark w h j.left.pilot.data y := by
    refine congr_touch (Prod.ext ((s.pinpoint ..).mpr ⟨d.param_ _, ?_⟩) rfl)
    rw [lensBase,j.plumb,b.plumb_low]
    exact (Disc.wheel_mounted b (g:=g) (u:=v.u)).base (j.spin s)
  erw [Wax.speech,a]; rfl
where
  congr_touch {X : Space R.k} {G : GD X} {t : Parameter G}
    {A x y hn hn' p p'} (e : x = y) :
    (⟨A,x,hn,p⟩ : t.Touch) = ⟨A,y,hn',p'⟩ := by cases e; rfl

variable [LinearOrder I] {v : Wax w h D}

lemma hears {y} (e : Bridle y (j.δ true))
    (r : v.Ready) (q : (Disc.wheel O b v.u g).Valid) :
    (v.record (Disc.wheel O b v.u g)).Hears (j.spin s) (j.say s v g y) := by
  rw [← j.speech]
  exact r.hears q _ s.alg e

lemma eq [HarnessLaw S]
    (H : LeapLaw S F) (j' : Jump b F)
    {m} (p : v.Playful m)
    (r : v.Ready) (q : (Disc.wheel O b v.u g).Valid)
    (e : j.cap s v.u g = j'.cap s v.u g)
    (a : D.shoulder ≤ j.cap s v.u g →
      (residual S.duo F).Near (.const s.through) j.x.strings j'.x.strings) :
    (v.record (Disc.wheel O b v.u g)).data (j.spin s) =
      (v.record (Disc.wheel O b v.u g)).data (j'.spin s) := by
  obtain ⟨y,⟨l⟩⟩ := HarnessLaw.lift s.env s.alg (j.δ true)
  obtain ⟨y',⟨l'⟩⟩ := HarnessLaw.lift s.env s.alg (j'.δ true)
  have u := j.hears s l r q
  have u' := j'.hears s l' r q
  erw [say,← e] at u'
  rw [u.eq,u'.eq]
  refine p.tuned (j.across H) (j'.across H) l l' r.clean.toFit ?_ u.good u'.good
  intro k
  rw [show s.through = 1/4*s.v by unfold Spring.through; ring] at a
  exact ⟨fun i => a k (false,i),fun i => a k (true,i)⟩

end Jump
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## RadioPost — Radio post

Descend the prices using a small parity ratio and a clopen
window meeting its translates only within small level.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround}
    {s : Spring F}

open Triangle Axle MulOpposite

section

abbrev InTune (d : ℝ) (x y : (residual S F).Strings) :=
  (residual S F).Near (.const d) x y

lemma radio_moves {x : (residual S F).Strings} {b : S.Coast} {j} {d}
    (st : j ∈ b.stab) :
    InTune d (j • x) (b.radio F) ↔ InTune d x (b.radio F) := by
  have eq : j • b.radio F = b.radio F := by
    rw [← Coast.radio_traj,(Coast.mem_stab ..).mp st]
  constructor
  · rw [← eq]
    -- avoid rewriting on rhs
    intro h
    rw [eq]
    simpa only [inv_smul_smul] using h.smul j⁻¹
  · intro h
    rw [← eq]
    exact h.smul j

lemma radio_pass {b : S.Coast} {x y : (residual S F).Strings} {r u}
    (p : Parity b r u x y) (w : r ≤ 1) {d} (z : 0 < d) (e : d ≤ u)
    (h : InTune d x (b.radio F)) : InTune d y (b.radio F) :=
  let lo := (h.mono (Depths.const_mono (mul_le_of_le_one_left z.le w))).crossNear
  (p d z e (.inl lo)).near.symm.trans h

lemma Spring.before {G : Ground} {F : FieldOver G} {s : Spring F} {a} (k : a ≤ 1/4) : a*s.v ≤ s.through := by
  refine (mul_le_mul_of_nonneg_right k s.pos.le).trans_eq ?_
  unfold Spring.through; ring

end

attribute [local instance_reducible] Roster.duo
variable {b : Badge S R.home}

namespace Jump

abbrev reach (j : Jump b F) (s : Spring F) (u) := Spin.radius (j.spin s) u

lemma reach_nonneg (j : Jump b F) (s : Spring F) {u} (p : 0 ≤ u) :
    0 ≤ j.reach s u := Spin.le_radius.mpr ⟨p,fun _ => Dives.zero⟩

lemma reach_le (j : Jump b F) (s : Spring F) (u) :
    j.reach s u ≤ u := (Spin.le_radius.mp le_rfl).1

lemma reach_eq (j j' : Jump b F) (H : LeapLaw S F)
    {r u} (w : r ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1/4)
    {i} (st : i ∈ (target b).coast.stab)
    (p : Parity (target b).coast r s.through (i • j.x.strings) j'.x.strings) :
    j.reach s u = j'.reach s u := by
  refine eq_of_forall_le_iff fun t => ?_
  rcases le_or_gt t 0 with z|z
  · exact iff_of_true (z.trans (j.reach_nonneg s u₀)) (z.trans (j'.reach_nonneg s u₀))
  rcases le_or_gt t u with k|k
  · rw [reach, reach, j.le_radius H s z k, j'.le_radius H s z k]
    have d := mul_pos z s.pos
    have e := Spring.before (s:=s) (k.trans u₁)
    exact (radio_moves st).symm.trans ⟨radio_pass p w d e, radio_pass p.symm w d e⟩
  · exact iff_of_false ((j.reach_le s u).trans_lt k).not_ge ((j'.reach_le s u).trans_lt k).not_ge

end Jump

/-- A lower normalized reach r (itself used as the parity ratio).
Usually proportional to u since g is much larger than shoulder. -/
structure Threshold (g u shoulder r : ℝ) : Prop where
  pos : 0 < r
  shallow : r ≤ u
  tiny : u ≤ 1/4
  broad : 0 < g
  high : g * (r/u) ≤ shoulder

namespace Threshold

variable {g u shoulder r : ℝ} (t : Threshold g u shoulder r)
include t

lemma upos : 0 < u := t.pos.trans_le t.shallow

lemma le_one : r ≤ 1 := (t.shallow.trans t.tiny).trans (by norm_num)

lemma audible (H : LeapLaw S F) {j : Jump b F} (e : shoulder ≤ j.cap s u g) :
    InTune (r*s.v) j.x.strings ((target b).coast.radio F) :=
  (j.le_radius H s t.pos t.shallow).mp
    ((div_le_div_iff_of_pos_right t.upos).mp
      ((mul_le_mul_iff_right₀ t.broad).mp (t.high.trans e)))

lemma pass {x y : (residual S F).Strings} {c : S.Coast}
    (p : Parity c r s.through x y) (e : InTune (r*s.v) x (c.radio F)) :
    InTune s.through x y :=
  (p _ s.through_pos le_rfl (.inl (e.mono (Depths.const_mono
    (mul_le_mul_of_nonneg_left (by unfold Spring.through; linarith only [s.pos]) t.pos.le))).crossNear)).near

end Threshold

variable {L : Setting R.duo}

def post (b : Badge S R.home) (W : Set L.Stone) (r : ℝ) : Stand L S.duo :=
  ⟨target b, draw b, L.plaques.diagram ⁻¹' W, r⟩

lemma post_window {W : Set L.Stone} {r} (c : IsClopen W) :
    (post b W r).window = W := L.plaques.extend_preimage_diagram c

def Hush (c : S.Coast) (N : Set R.JAll) (s : Spring F) (r : ℝ) : Prop :=
  ∀ x, InTune (r*s.v) x (c.radio F) → ∀ i ∈ N, InTune s.through x (i • x)

structure OnAir (b : Badge S R.home) (W : Set L.Stone) (s : Spring F) (r : ℝ) : Prop where
  clopen : IsClopen W
  isolated : Isolated (target b) (draw b)
  hush : Hush (target b).coast {i | i ∈ (target b).coast.stab ∧
    ∃ d ∈ W, op i⁻¹ • d ∈ W} s r

namespace OnAir

variable {g u shoulder r : ℝ} {W : Set L.Stone} (a : OnAir b W s r)
include a

lemma valid (t : Threshold g u shoulder r) : (post b W r).Valid :=
  ⟨L.plaques.diagram_preimage_mem a.clopen,
    draw_zero b (fun _ => rfl), a.isolated,t.pos,t.le_one⟩

variable {J C I : Type} [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]
    [Nonempty C]
    {O : Layer S} [IsIso O.forget] {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {D : Dialect J C S.Panel I}
    [LinearOrder I] {v : Wax w h D}

lemma plays [HarnessLaw S]
    (t : Threshold g v.u D.shoulder r) (H : LeapLaw S F)
    {m} (p : v.Playful m) (v' : v.Clearance (Disc.wheel O b v.u g)) :
    (v.record (Disc.wheel O b v.u g)).Plays (post b W r) s v.u := by
  refine v'.ready.plays v'.valid ?_
  rintro _ _ ⟨_,_,d,i,l,l',dl,dl',st,h⟩
  rw [post_window a.clopen] at dl dl'
  let j : Jump b F := ⟨_,_,l⟩
  let j' : Jump b F := ⟨_,_,l'⟩
  refine j.eq s H j' p v'.ready v'.valid
    (congrArg (fun x => g * (x / v.u)) (j.reach_eq j' H t.le_one t.upos.le t.tiny st h)) ?_
  intro e
  have lo := t.audible H e
  exact (a.hush _ lo i ⟨st,d,dl,dl'⟩).trans (t.pass h ((radio_moves st).mpr lo))

end OnAir
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Receipt — Receipting the fares

A Wax turned over a radio post plays a family of tariffs. Here
we unravel further properties at all physical strings in the residual
scene. This serves two purposes: first to supply control of prices
as required for vertical activation, second to know the basis of
the prices to be able to back them with wage capacity.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround}

open Axle MulOpposite Insertion

attribute [local instance_reducible] Roster.duo

namespace Wax

variable {J C I : Type} [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]
    [Nonempty C]
    {O : Layer S} [IsIso O.forget] {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {D : Dialect J C S.Panel I}
    [LinearOrder I]
    {L : Setting R.duo} {s : Spring F}
    {v : Wax w h D} {b : Badge S R.home} {W : Set L.Stone} {g r : ℝ}

def ticket (v : Wax w h D) (s : Spring F)
    (b : Badge S R.home) (W : Set L.Stone) (g r : ℝ)
    (x : (residual S.duo F).Strings) (d : L.Stone) (k : D.Track) : ℝ :=
  (post b W r).tariff s ((v.record (Disc.wheel O b v.u g)).cost v.u k) x d

structure Approved (v : Wax w h D) (s : Spring F)
    (b : Badge S R.home) (W : Set L.Stone) (g r : ℝ) : Prop where
  air : OnAir b W s r
  threshold : Threshold g v.u D.shoulder r
  clearance : v.Clearance (Disc.wheel O b v.u g)
  playful : ∃ m, v.Playful m
  leap : LeapLaw S F

structure Receipt (v : Wax w h D) (s : Spring F)
    (b : Badge S R.home) (W : Set L.Stone) (g r : ℝ)
    (x : (residual S.duo F).Strings) (d : L.Stone) where
  j : Jump b F
  y : S.sailSpace F.ring
  e : Bridle y (j.δ true)
  i : R.duo.JAll
  win : op i⁻¹ • d ∈ W
  parity : Parity (target b).coast r s.through j.x.strings (i • x)
  price (k) : v.ticket s b W g r x d k = (s.v*v.u) * ((j.say s v g y).sounds D).part k

namespace Approved

variable (a : v.Approved s b W g r)

include a

lemma valid : (post b W r).Valid := a.air.valid a.threshold

lemma fit : D.Fit := a.clearance.ready.clean.toFit

variable [HarnessLaw S]

lemma plays :
    (v.record (Disc.wheel O b v.u g)).Plays (post b W r) s v.u :=
  let ⟨_,p⟩ := a.playful
  a.air.plays a.threshold a.leap p a.clearance

lemma peddle [DeputyLaw S.duo] (k) :
    ∃ h,
      Cast h ((v.record (Disc.wheel O b v.u g)).cost v.u k) ∧
      ((post b W r).axle h).Good ∧
      ((post b W r).axle h).Weather s.t s.through (fun x d => v.ticket s b W g r x d k) :=
  (a.plays k).peddle a.valid

lemma receipt (x d) :
    v.ticket s b W g r x d = 0 ∨ Nonempty (v.Receipt s b W g r x d) := by
  by_cases h : ∃ z, (post b W r).Sees s x d z
  · right
    obtain ⟨z,hz⟩ := h
    have hz' := hz
    obtain ⟨i,_,eq,pin,_,dep,p⟩ := hz
    rw [eq] at p
    let j : Jump b F := ⟨_,_,dep⟩
    obtain ⟨y,⟨e⟩⟩ := HarnessLaw.lift s.env s.alg (j.δ true)
    refine ⟨⟨j,y,e,i,?_,p.symm,?_⟩⟩
    · rw [← post_window (b:=b) (r:=r) a.air.clopen]
      exact pin.2
    · intro k
      let R := v.record (Disc.wheel O b v.u g)
      refine ((a.plays k).tariff_eq a.valid hz').trans ?_
      change _ * (v.u * (R.data (j.spin s)).part k) = _
      rw [mul_assoc,(j.hears s e a.clearance.ready a.clearance.valid).eq]
  · exact .inl (funext fun _ => Stand.tariff_zero h)

end Approved

namespace Receipt

variable {x : (residual S.duo F).Strings} {d}
    (c : v.Receipt s b W g r x d) (a : v.Approved s b W g r)

abbrev say := c.j.say s v g c.y

abbrev mark := s.mark w h c.j.left.pilot.data c.y

include a

lemma good : c.say.Good D :=
  (c.j.hears s c.e a.clearance.ready a.clearance.valid).good

lemma test :
    D.Test v.m.F v.m.K c.say.x (v.m.ready D.T v.P v.u c.mark) :=
  a.clearance.ready.clean.test a.clearance.ready.law _

lemma radius (p : 0 < c.j.reach s v.u) :
    InTune (c.j.reach s v.u*s.v) (c.i • x) ((target b).coast.radio F) :=
  let k := c.j.reach_le s v.u
  radio_pass c.parity a.threshold.le_one (mul_pos p s.pos)
    (Spring.before (k.trans a.threshold.tiny))
    ((c.j.le_radius a.leap s p k).mp le_rfl)

lemma well (k : Knot J C D.d) :
    (s.v*v.u)*(c.say.tip D k).apex ≤ (D.d*g)*(c.j.reach s v.u*s.v) := by
  have u := a.threshold.upos
  have b : (c.say.tip D k).apex ≤ D.d*(g*(c.j.reach s v.u/v.u)) :=
    (Speech.bound a.fit (c.good a) (.inr (k,none))).2
  refine (mul_le_mul_of_nonneg_left b (mul_pos s.pos u).le).trans_eq ?_
  field_simp

variable {k : Knot J C D.d} (n : ¬ (c.say.tip D k).Flat)
include n

private lemma shoulder : D.shoulder ≤ c.say.cap :=
  ((c.good a).discount_box a.fit n).1

lemma root :
    InTune (r*s.v) c.j.x.strings ((target b).coast.radio F) :=
  a.threshold.audible a.leap (c.shoulder a n)

lemma heard :
    InTune s.through (c.i • x) c.j.x.strings :=
  (a.threshold.pass c.parity (c.root a n)).symm

lemma lit [Nonempty J] [Fintype I] [Nonempty I] : c.say.Lit D := by
  refine Speech.Lit.lights a.fit n (c.test a) ?_
  have h := a.threshold
  have pos : 0 < c.say.cap := (mul_pos h.broad (div_pos h.pos h.upos)).trans_le
    (h.high.trans (c.shoulder a n))
  have foot := (c.j.hears s c.e a.clearance.ready a.clearance.valid).support pos
  have y := a.clearance.hits (c.j.spin s) foot c.y
  rw [c.j.speech] at y
  exact y

end Receipt

end Wax
end OAI.NumberTheory.Langlands.LatticeModifications.Link
