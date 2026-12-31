module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Reading
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.PorticoFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight.Recoil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.ScaleCurrent
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.QuayGood

/-!
# Ridge: reverse rotation carriage

A rig model for `A` gives one on exactly the same space for
`r.turn A`, even with slack; rotating the matrix gives the change
of presentation on actors.

This supplies the explicit freight `back`, in the direction
from original to rotated rig. Each leg first rotates, then goes
higher with an ordinary Rig Arrow; it comes with a Portico.
We don't ask in the chord to answer particular calls; this is
for carrying geometric measurements up to a common rig.

* `launch`: legs to every sufficiently high active target.
* `tunnel`: the Portico gives the geometry of this carriage.
* `recoil`: carrying via Meridian and then using `back` undoes
  the effect on prices, up to ordinary local transport between
  starting and ending rigs, if given such transport. This uses
  rotation of probes.

Intended application: reversal of a measurement Bridge. Indeed
one may take `roll_accord` at exactly matched ordnance (via
`match_turn`) and dials; `recoil` is the Recoil input for
`Accord.recoil` here (under the respective hypotheses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession

namespace Ridge

open _root_.CategoryTheory AG Shape

variable {R : Roster} {S : Shape R} (r : S.Rotor) {A : Ordnance S} {O : Layer S}
  (M : Model O A.T) {U V : R.Alg}

/-- Read a rotated actor on the original presentation. -/
def castActor (x : M.space U) (a : r.dst.Actor O.level U) : S.Actor O.level U :=
  r.symm.actor ((r.layer O).base.app (M.map.app x)) a

lemma uncast (x : M.space U) (a : r.dst.Actor O.level U) :
    r.actor (O.base.app (M.map.app x)) (castActor r M x a) = a := by
  have e := r.actor_right ((r.matrix O.level).app (O.base.app (M.map.app x))) a
  rw [r.matrix_left] at e
  exact e

variable {r M} {x : M.space U} {a : r.dst.Actor O.level U}

lemma castFits (x : M.space U) {q : S.inputs U} (ha : a.Fits (r.input.app q)) :
    (castActor r M x a).Fits q := by
  have h := r.symm.fits_actor ha ((r.layer O).base.app (M.map.app x))
  rw [r.input_left] at h
  exact h

lemma castLift (x : M.space U) {q : S.inputs U} {s : r.dst.inputs U}
    (e : r.input.app q = s) (ha : a.Fits s)
    (g : Allowed (M.flexBase.app x) q) (k : Allowed (M.flexBase.app x) s) :
    O.lift q (castActor r M x a) (M.map.app x) (castFits x (e.symm ▸ ha)) g =
    (r.layer O).lift s a (M.map.app x) ha k := by
  refine (r.layer_lift O q _ _ _ g).symm.trans ?_
  exact (r.layer O).lift_congr e (uncast r M x a) rfl

lemma castMap (f : U ⟶ V) (x : M.space U) (a : r.dst.Actor O.level U) :
    Actor.map f (castActor r M x a) =
      castActor r M (M.space.map f x) (Actor.map f a) := by
  erw [castActor, castActor, M.map.naturality, (r.layer O).base.naturality]
  exact (r.symm.actor_map ..).symm

variable (r M)

/-- Input of rotated model. -/
def cue : M.space ⟶ r.dst.inputs := M.input ≫ r.input

def spin (a : r.dst.Actor O.level U) (x : M.space U)
    (ha : a.Fits ((cue r M).app x)) : M.space U :=
  M.act.act _ _ (castFits x ha)

lemma spin_frame (a : r.dst.Actor O.level U) (x : M.space U)
    (ha : a.Fits ((cue r M).app x)) :
    (r.layer O).base.app (M.map.app (spin r M a x ha)) =
      ha.act ((r.layer O).base.app (M.map.app x)) := by
  have g : Allowed (M.flexBase.app x) (M.input.app x) := by
    rw [M.input_eq]
    exact A.T.allowed _
  have act : M.map.app (spin r M a x ha) =
      (r.layer O).lift _ a (M.map.app x) ha (r.allowed g) := by
    rw [spin, M.equivariant.act]
    refine Eq.trans ?_ (castLift x rfl ha g _)
    exact O.lift_congr (M.input_eq x).symm rfl rfl
  rw [act]
  exact (r.layer O).base_lift ..

lemma castMul (a b : r.dst.Actor O.level U) (x : M.space U)
    (hb : b.Fits ((cue r M).app x)) :
    castActor r M x (a*b) =
      castActor r M (spin r M b x hb) a * castActor r M x b := by
  unfold castActor
  rw [spin_frame]
  exact r.symm.actor_mul hb _

def act : Reframe O.level (cue r M) where
  act := spin r M
  app_act _ _ _ := congrArg r.input.app (M.act.app_act ..)
  map_act f a x _ := (M.act.map_act ..).trans (M.act.act_congr (castMap f x a) rfl)
  act_one x := (M.act.act_congr (r.symm.actor_one _) rfl).trans (M.act.act_one x)
  act_mul a b x ha hb := by
    have g : (castActor r M (spin r M b x hb) a).Fits (M.input.app x) :=
      castFits (spin ..) ha
    exact (M.act.act_congr (castMul r M a b x hb) rfl).trans
      (M.act.act_mul _ _ x g (castFits x hb))

variable {r} (μ : r.Mild)

def model (μ : r.Mild) (M : Model O A.T) : Model (r.layer O) (r.turn A).T where
  space := M.space
  map := M.map
  input := cue r M
  act := act r M
  equivariant := by
    refine Reframe.equivariant_mk (fun x => ?_) (fun a x ha => ?_)
    · change (r.turn A).T.input.app (M.flexBase.app x) = r.input.app (M.input.app x)
      erw [M.input_eq, (r.match_turn μ A).input]
    · refine (M.equivariant.act _ x (castFits x ha)).trans ?_
      have e := (r.match_turn μ A).input (M.flexBase.app x)
      exact castLift x e (by rwa [← e, ← M.input_eq]) (A.T.allowed _) (Trait.allowed _ _)

def gd (μ : r.Mild) (M : Model O A.T) : GD.Map (model μ M).gd M.gd (𝟙 M.space) where
  arr := {
    app := fun a => ⟨a.src, castActor r M a.src a.actor, castFits (M := M) a.src a.fits⟩
    naturality := fun f a => Reframe.Arrow.ext rfl (castMap (M := M) f a.src a.actor).symm
  }
  src _ := rfl
  tgt _ := rfl
  comp a b hab := Reframe.Arrow.ext rfl ((castMul r M b.actor a.actor a.src a.fits).trans
    (congrArg (fun x => castActor r M x b.actor * castActor r M a.src a.actor) hab))

lemma nice (h : M.Nice) : (model μ M).Nice where
  layer := r.layer_valid O h.layer
  charted := h.charted
  proper := h.proper
  iso := h.iso
  dense := h.dense
  ample := by
    obtain ⟨L,k⟩ := h.ample
    exact ⟨L.pull (gd μ M) (fun _ _ => id), k⟩
  normal := h.normal

/-! ## Slack

A nudge after rotation can be lifted using a nudge on the original
presentation. On a lap-one panel the adjustment needed there takes
a pth root after an extra factor due to slack (multiply by
margin^(p−1) before rooting).
-/

variable (r A)

/-- Backward adjustment. -/
def adjust (m : ℕ) (t : R.Coord U) (e : r.dst.inputs U) : S.inputs U :=
  r.symm.input.app fun j =>
    R.margin m t ^ ((r.scale (r.panel.symm j) : ℕ) - 1) * e j

lemma map_adjust (f : U ⟶ V) (m : ℕ) (t : R.Coord U) (e : r.dst.inputs U) :
    S.inputs.map f (adjust r m t e) =
    adjust r m (R.line.map f t) (r.dst.inputs.map f e) := by
  unfold adjust
  refine (r.symm.input.naturality f _).symm.trans ?_
  apply congrArg
  funext j
  let g := (core.map R.p f).hom
  rw [← Ground.map_margin]
  change g (_ * e j) = g _ ^ _ * g (e j)
  rw [map_mul,map_pow]

private lemma fee_exponent (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    (a-1)*k + (k-1) = a*k - 1 := by
  cases a with
  | zero => omega
  | succ b => rw [Nat.succ_mul, Nat.succ_sub_one]; omega

private lemma fee_relaxed (m : ℕ) (t : R.Coord U) (i : S.Panel) :
    R.relaxed m t (A.N i) ^ (r.scale i : ℕ) *
      R.margin m t ^ ((r.scale i : ℕ) - 1) =
      R.relaxed m t ((r.turn A).N (r.panel i)) := by
  rw [Rotor.turn_n]
  cases A.N i with
  | none => simp [Ground.relaxed,(r.scale i).pos.ne']
  | some n =>
    have hp : 0 < R.p := (Fact.out : R.p.Prime).pos
    rw [Ground.relaxed, Option.map_some, Ground.relaxed, PNat.mul_coe,
      ← pow_mul, ← pow_add, fee_exponent _ _ (by positivity) (r.scale i).pos,
      mul_assoc, mul_comm (n : ℕ)]

lemma nudge (μ : r.Mild) (m : ℕ) (t : R.Coord U) (e : r.dst.inputs U) :
    r.input.app (A.T.nudge A.N m t (adjust r m t e)) =
      (r.turn A).T.nudge (r.turn A).N m t e := by
  funext j
  obtain ⟨i,rfl⟩ := r.panel.surjective j
  erw [μ.input_pow, Trait.nudge, Trait.nudge, μ.add_pow, mul_pow,
    ← (r.match_turn μ A).input, μ.input_pow, ← μ.input_pow (adjust r m t e),
    adjust, r.input_right, ← mul_assoc]
  rw [Equiv.symm_apply_apply, fee_relaxed]

variable {r A M} {m : ℕ}

lemma slack_congr (s : M.Slack A.N m) {x : M.space U}
    {e f : S.inputs U} {a b : S.Actor O.level U} {ha hb}
    (ef : e = f) (ab : a = b) :
    s.lift x e a ha = s.lift x f b hb := by cases ef; cases ab; rfl

def slack (s : M.Slack A.N m) : (model μ M).Slack (r.turn A).N m where
  lift x e a ha := s.lift x (adjust r m (M.flexBase.app x) e) (castActor r M x a)
    (castFits (M := M) x (by erw [nudge r A μ]; exact ha))
  over x e a ha := (s.over ..).trans
    (castLift (M := M) x (nudge r A μ m _ e) ha _ _)
  natural f x e a _ := (s.natural f ..).trans (slack_congr s
    ((map_adjust r f ..).trans (congrArg (fun t => adjust r m t _)
      (M.flexBase.naturality f x).symm)) (castMap (M := M) f x a))
  specialize _ _ _ _ hx := s.specialize _ _ _ _ hx

lemma loose (h : M.Loose A.N) : (model μ M).Loose (r.turn A).N :=
  h.imp fun _ => Nonempty.map (slack μ)

end Ridge

/-! ## Backport -/

namespace Ridge

open _root_.CategoryTheory AG Shape Ordnance Canal

variable {R : Roster} {S : Shape R} {r : S.Rotor} {A : Ordnance S}
  [Subsingleton R.I] [Rotor.GimbalAPI R]
  (μ : r.Mild) (X : A.Rig)

/-- Whole rig, rotated. -/
def rotated : (r.turn A).Rig where
  O := r.layer X.O
  r := μ.reading X.O X.r
  M := model μ X.M
  nice := nice X.M μ X.nice
  loose := loose μ X.loose
  high := X.high

variable {μ X} {Y : (r.turn A).Rig} (a : (rotated μ X).Arrow Y)

set_option backward.isDefEq.respectTransparency.types false in
def port : Portico Y.M X.M (𝟙 _) where
  tgt := a.map.map
  base x := by
    change (rotated μ X).O.t.app ((rotated μ X).M.map.app (a.map.map.app x)) = _
    rw [← Space.comp_app a.map.map, a.map.over, Space.comp_app, a.map.layer.t,
      a.unit, R.ram_one]
    rfl
  map := ((Y.M.gd.restrictMap (𝟙 _)).trans a.equivariant.map).trans (gd μ X.M)
  cover := .id _

variable {b : Bar R}

/-- Follow any ray back to an unrotated inspector, picked using a
rotated ray. -/
lemma port_ray {s : Ray r.dst b} {d : A.D.Stone} {y : Y.M.space b.v.R}
    (h : Here Y.M Y.r.scan s d y) :
    ∃ t : Ray S b, (wheel r).current.link t s ∧
      Here X.M X.r.scan t d ((port a).tgt.app y) := by
  have k : Here (rotated μ X).M (rotated μ X).r.scan s d (a.map.map.app y) :=
    h.map _ a.unit a.reads
  obtain ⟨i, hi, Q⟩ := μ.reading_star X.O X.r s.i
  refine ⟨⟨(r.symm.matrix ⊤).app s.x, i, ?_⟩,
    ⟨(r.matrix_right ⊤ s.x).symm, hi⟩, k.time, ?_, ?_⟩
  · have e : s.i.x = (r.matrix ⊤).app i.x := hi.1
    erw [← (r.symm.matrix ⊤).naturality b.red s.x, s.match_x, e]
    exact r.matrix_left ..
  · exact (r.matrix_left _ _).symm.trans
      ((congrArg (r.symm.matrix _).app k.data).trans (r.symm.matrix_forget le_top s.x))
  · exact k.pick.trans (congrArg Subtype.val (Q d))

lemma port_traces [VNearAPI R.k] {Z : (r.turn A).Rig} {f}
    (h : Traces X.M Z.M X.r.scan Z.r.scan (wheel r).current.link f) :
    Traces Y.M Z.M Y.r.scan Z.r.scan Eq ((port a).fee.comp f) := by
  rintro c r _ _ x _ rfl hx hz e
  obtain ⟨_, l, hp⟩ := port_ray a hx
  exact ((port a).eval_fee c.v x hx.nz (f e)).trans (h l hp hz e)

include a in
lemma level_le : (X.O.level : ℕ∞) ≤ Y.O.level :=
  a.map.layer.le

variable {U : R.Alg}

def actor (y : Y.M.space U) (q : r.dst.Actor Y.O.level U) : S.Actor X.O.level U :=
  castActor r X.M ((port a).tgt.app y) (Actor.lower (level_le a) q)

lemma port_actor (c : (Y.M.gd.restrict (𝟙 _)).arr U) :
    ((port a).map.arr.app c).actor = actor a (Y.M.gd.src.app c.val) c.val.actor :=
  rfl

private lemma port_tracks (c : (Y.M.foyer (𝟙 _)).arr U) :
    ∃ x, r.actor x ((port a).spMap.arr.app c).actor =
      Actor.lower (level_le a) c.val.actor := by
  rw [Portico.sp_actor, port_actor]
  refine ⟨_, (uncast r X.M _ _).trans ?_⟩
  exact congrArg (Actor.lower (level_le a)) (Actor.lower_refl c.val.actor)

/-- Reverse horizontal price. -/
lemma port_hrz (pos : (1 : ℕ∞) ≤ X.O.level) (w) :
    EPicR.pull (port a).roof.forget (Y.M.special.hrz w) =
    EPicR.pull (port a).roof.map (X.M.special.hrz (r.symm.width w)) := by
  have hi := pos.trans (level_le a)
  rw [Y.M.special.hrz_eq hi, X.M.special.hrz_eq pos, ← EPicR.pull_comp, ← EPicR.pull_comp]
  apply Rotor.Tracks.widthPrice _ μ
  intro U c
  obtain ⟨x,e⟩ := port_tracks a c
  refine ⟨(S.forget pos).app x, ?_⟩
  exact ((r.actor_lower pos x _).trans
    ((congrArg (Actor.lower pos) e).trans (Actor.lower_lower ..))).symm

/-! ## Offset actors -/

variable {V : R.Alg}

lemma actor_map (f : U ⟶ V) (y : Y.M.space U) (b : r.dst.Actor Y.O.level U) :
    actor a (Y.M.space.map f y) (Actor.map f b) = Actor.map f (actor a y b) := by
  rw [actor, actor, (port a).tgt.naturality, Actor.lower_map, castMap]

lemma port_frame (y : Y.M.space U) :
    (r.matrix X.O.level).app (X.O.base.app (X.M.map.app ((port a).tgt.app y))) =
      (r.dst.forget (level_le a)).app (Y.O.base.app (Y.M.map.app y)) := by
  change (rotated μ X).O.base.app
    ((rotated μ X).M.map.app (a.map.map.app y)) = _
  rw [← Space.comp_app a.map.map, a.map.over, Space.comp_app]
  exact a.map.layer.base _

omit [Subsingleton R.I] [Rotor.GimbalAPI R] in
private lemma act_eq {n : ℕ∞} {p : S.inputs U} {b c : S.Actor n U}
    (h : b.Fits p) (j : c.Fits p) (x : S.atlas n U) (e : b = c) :
    h.act x = j.act x := by cases e; rfl

lemma actor_fits (y : Y.M.space U) {p : S.inputs U} {q : r.dst.inputs U}
    {b : r.dst.Actor Y.O.level U} (h : b.Fits q) (e : r.input.app p = q) :
    (actor a y b).Fits p := castFits _ (by rw [e]; exact h.lower _)

/-- The change of actor applies even on raw frames. -/
lemma actor_raw (x y : Y.M.space U) {p : S.inputs U} {q : r.dst.inputs U}
    {b : r.dst.Actor Y.O.level U} (h : b.Fits q) (e : r.input.app p = q)
    (hy : Y.O.base.app (Y.M.map.app y) = h.act (Y.O.base.app (Y.M.map.app x))) :
    (actor_fits a x h e).act (X.O.base.app (X.M.map.app ((port a).tgt.app x))) =
      X.O.base.app (X.M.map.app ((port a).tgt.app y)) := by
  subst q
  apply (Function.LeftInverse.injective (r.matrix_left X.O.level))
  rw [r.matrix_act, port_frame a y, hy, h.forget_act, port_frame a x]
  exact act_eq _ _ _ (uncast ..)

set_option backward.isDefEq.respectTransparency.types false in
/-- Reservedness at every offset: a pair of actors gets the
prescribed nominal-arrow lifting on the portico upon any restriction
to the special fibre. (Conclusion spells out `Portico.Reserved`.) -/
lemma port_reserves (s : Y.M.FlexLift (r.turn A).N)
    (x : Y.M.space U) (e : r.dst.inputs U) (b : r.dst.Actor Y.O.level U)
    (h) {V} (f : U ⟶ V)
    (hx : Y.M.flexBase.app (Y.M.space.map f x) = (0 : R.Coord V)) :
    ∃ c, (Y.M.gd.restrict (𝟙 _)).Edge c
      (Y.M.space.map f x) (Y.M.space.map f (s.lift x e b h)) ∧
      c.val.actor = Actor.map f b ∧
      ((port a).map.arr.app c).actor = Actor.map f (actor a x b) := by
  rw [s.natural, s.special _ _ _ _ hx]
  have fit : (Actor.map f b).Fits (Y.M.input.app (Y.M.space.map f x)) := by
    rw [Y.M.input_eq, hx, Trait.input_zero]
    have k := h.map f
    rwa [Trait.map_adjust, ← Y.M.flexBase.naturality, hx, Trait.adjust_at_zero] at k
  exact ⟨⟨_, _, ⟨_, _, fit⟩, rfl, rfl⟩, ⟨rfl,rfl⟩, rfl, actor_map ..⟩

end Ridge

/-! ## Freight -/

namespace Ridge

open _root_.CategoryTheory AG Shape Ordnance Canal Filter

variable {R : Roster} {S : Shape R} (r : S.Rotor) (A : Ordnance S) (σ : Type)

def chord : Chord A σ (r.turn A) σ :=
  ⟨fun _ _ => False, .id, False⟩

variable {r A σ}
  [Subsingleton R.I] [Rotor.GimbalAPI R]
  {μ : r.Mild} {X : A.Rig} {Y : (r.turn A).Rig}
  (d : Dial S σ) (a : (rotated μ X).Arrow Y)

/-- The map realizing reverse carriage on both widths and fees. -/
def path :
    ((A.alcove d).q X).Map (((r.turn A).alcove (r.dial d)).q Y) :=
  ⟨.id,(port a).fee⟩

variable [Finite σ]

lemma path_width (w) : (path d a).wd w = w :=
  Counter.Map.wd_id (P := (A.alcove d).q X) _

def back (μ : r.Mild) (A : Ordnance S) (d : Dial S σ) :
    Freight (A.alcove d) ((r.turn A).alcove (r.dial d)) (chord r A σ) :=
  ⟨fun {X Y _ _} i => ∃ a : (rotated μ X).Arrow Y, i.map = path d a⟩

variable [VNearAPI R.k]

lemma tunnel (g : A.Body) (h : (r.turn A).Body) :
    (path d a).Tunnel (port a).roof where
  zar := (port a).gate_surj
  nonneg hw := by simpa only [path_width] using hw
  rational := (port a).fee_rational
  eff hd := ((port a).fee_eff_supp (h.day Y.cell).good.toRegular (g.day X.cell).good hd).1
  scalar := ⟨1,one_pos,by rw [one_smul]; exact (port a).fee_scalar⟩
  supp hd := (port a).gate_supp (h.day Y.cell).good.toRegular (g.day X.cell).good hd
  cl := (port a).cl_fee
  hor w := by
    rw [path_width]
    have eq := port_hrz a (g.pos X.cell) (r.width (d.width w))
    rw [r.width_left] at eq
    exact eq

lemma launch [Counter.TunnelAPI R.toGround] (μ : r.Mild)
    (g : A.Body) (h : (r.turn A).Body)
    (x : (A.alcove d).shelf.Active X) :
    ∀ᶠ Y : (r.turn A).Rig in atTop, ∀ y : ((r.turn A).alcove (r.dial d)).shelf.Active Y,
      ∃ i : Freighter (chord r A σ) x y, (back μ A d).ships i := by
  filter_upwards [eventually_ge_atTop (rotated μ X)] with Y hy
  obtain ⟨a⟩ := hy
  intro y
  exact ⟨{
    map := path d a
    base := rfl
    good := (tunnel d a g h).good (h.day Y.cell).sees
    lit := by intro w _ k; rwa [path_width]
    run := fun _ _ k => k.elim
  }, a, rfl⟩

lemma recoil [ChartedAPI R.k] [Probed (r.turn A)] (μ : r.Mild) :
    (back μ A d).Recoil
      (freight (B := r.turn A) ((r.turn A).alcove (r.dial d)) (A.alcove d)
        (r.rollChord A (r.turn A) .id) (wheel r).current) := by
  rintro Z X Y z x y i j hi ⟨a,e⟩ k hk
  obtain ⟨v,hv⟩ := Freight.local_arr hk
  have t := port_traces a hi
  apply Counter.Map.ext
  · exact (congrArg₂ LinearMap.comp j.base i.base).trans k.base.symm
  rw [← hv,e]
  exact t.uniq (Probed.tested Y) Z.nice.toValid (slip v) (fun _ _ m => ⟨m,rfl⟩)

end Ridge
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession
