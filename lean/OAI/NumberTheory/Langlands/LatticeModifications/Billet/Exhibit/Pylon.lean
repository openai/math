module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskPit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Instrument
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Table
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Silver.Refine

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit

section Geometry

open Set ArithmeticIntersections Arith Supply Wall Filigree Solo Twilight
open FieldSetup _root_.OAI.NumberTheory.Langlands.LatticeModifications.Profile Gild

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {R : Type} {L : Lineup W R} {m : L.Seal} {e : Exhibit L m}

private lemma point_play (c : e.Coastal) (x : e.s.I → ℤ) (d) :
    e.point x d =
      (Pose.play e.s.levels ((peak (L.g d)).tags false) (Coil.beta _).z (fun _ => rfl)
        (Pose.map (e.map d) (rubbing e.s x))).string := by
  unfold point Shape.Center.face
  rw [c.mask, one_mul, map_rubbing]
  rfl

variable [HaveSilver] [S.InstrumentLaw]

open MGL

-- Choose one arithmetic test for each trajectory summand. It reads correctly at all donors.
set_option backward.isDefEq.respectTransparency.types false in
private lemma coastal_site (c : e.Coastal) (x : e.s.I → ℤ)
    (h : MGL S.n (Adele F)) (hh : ∀ d, primePart (L.donor d).p h = 1)
    (y : ∀ d, (peak (L.g d)).Site false)
    (str : ∀ d, (y d).string = e.point x d) (lab : ∀ d, (y d).label = toAuto h)
    (t : S.clock.Color)
    (strict : ∀ _ : R, S.clock.Strict (L.a.order false) t)
    (band : ∀ d i, t i ∈ Icc shutter (shutter + Digit.logP (L.donor d).p))
    (aux : ∀ d i, S.AuxSpans (L.donor d).p t i)
    (w : S.clock.Variant) (j : ℝ) (b : S.clock.Summand) :
    ∃ v : S.Viol (S.Idx b), v.Step ∧ ∀ d, v.Reads (L.donor d).l ((y d).path (S.dial t w) b j) := by
  obtain ⟨i, inlay⟩ := c.inlay
  let p := rubbing e.s x
  cases b with
  | none =>
    obtain ⟨u, step, reads⟩ :=
      HaveSilver.readings (a := L.a) (s := false) m.val h e.s.levels p.1 t w j
    refine ⟨_, step.viol i, fun d => Silver.Reads.viol ?_ (inlay d)⟩
    refine reads _ (L.donor d).l (e.map d) (y d) (hh d) (strict d) (band d) (lab d) ?_
    rw [str, point_play c, Pose.play_strike]
    rfl
  | some a =>
    refine ⟨_, InstrumentLaw.step a i (fun _ => p.2 a) (S.dial t w) j, fun d => ?_⟩
    refine InstrumentLaw.reads _ w j (y d) (inlay d) rfl (strict d).basic (aux d a) ?_
    rw [str, point_play c, Pose.play_aux]
    rfl

-- At a given chart point and market label, choose a family of pairs with readings for
-- every trigger (including after archimedean offsets).
private theorem Coastal.pylon (c : e.Coastal) (ord : L.a.Ordinary) (J : S.Leg → Bool)
    (f : Face) (X : Col → S.clock.Color)
    (short : ∀ d, (Style.mk L.a J).Short (L.donor d).p f X)
    (x : e.s.I → ℤ) (y) (hy : y ∈ e.market) :
    ∃ z : ∀ d, (peak (L.g d)).Pair,
      (∀ d, (z d).string false = e.point x d ∧ (z d).label = y) ∧
      ∀ (b : S.clock.Summand) (τ : Trigger S f),
        ∃ v : S.Viol (S.Idx b), v.Step ∧
          ∀ d, v.Reads (L.donor d).l (τ.path (t := L.t X d) (fun _ => z d) b) := by
  obtain ⟨h, rfl, white⟩ := c.white hy
  have (d : R) :
      ∃ z : (peak (L.g d)).Pair, z.string false = e.point x d ∧ z.label = toAuto h := by
    have ok : (peak (L.g d)).Complete := Scope.Quake.ordinary_complete ord
    obtain ⟨z, hz⟩ := (ok false).2 ⟨e.point x d, toAuto h⟩
    exact ⟨z, congrArg Scope.Quake.Site.string hz, congrArg Scope.Quake.Site.label hz⟩
  choose z hz using this
  refine ⟨z, hz, ?_⟩
  intro b τ
  let site d := τ.site (t := L.t X d) (fun _ => z d)
  let col := τ.col.val
  have mem : col ∈ f := τ.col.prop
  refine coastal_site c x (h * Offset.adel τ.offset) ?_ site (fun d => (hz d).1) ?_ (X col)
    (fun d => ((short d).clear _ mem).1)
    (fun d => (short d).band _ mem) (fun d => (short d).aux _ mem)
    τ.variant τ.shift b
  · intro d
    rw [map_mul, white d, one_mul]
    exact primePart_ofArch ..
  · intro d
    rw [toAuto_mul, ← (hz d).2]
    rfl

end Geometry

open WireSys

open ArithmeticIntersections Arith Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

section Push

variable {B : Backdrop} {W V : WireSys B.N} [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p}
  {y : ℕ → S.QuakeShape} {f : Face} {t : Tuner}

private def push (φ : Broadcast S B V f t) (i : V.Emb W) :
    Broadcast S B W f t where
  raw k g n := i (φ.raw k g n)
  heat q n := i (φ.heat q n)

private lemma screen_push [VelocityKit.{0}]
    (x : Mission W o l y) (cx : x.Valid) (c : x.Seat f) (i : V.Emb W)
    (φ : Broadcast S B V f t) (D : ℝ) (h : φ.Screen (x.through i) c D) :
    (push φ i).Screen x c D where
  valid := cx
  tuner := h.tuner
  raw hM fit := by
    obtain ⟨M, a, license, reads⟩ := h.raw hM fit
    refine ⟨M, a, license, fun n => ?_⟩
    obtain ⟨_, r⟩ := reads n
    exact ⟨_, r.receives, r.encloses⟩
  heat hs fit := by
    obtain ⟨M, a, license, reads⟩ := h.heat hs fit
    refine ⟨M, a, license, fun n => ?_⟩
    obtain ⟨_, r⟩ := reads n
    exact ⟨_, r.receives, r.encloses⟩

end Push

open FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk Basin Twilight
open FieldSetup

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [HaveSilver] [S.InstrumentLaw]
  {W : Palace S} {T : Tower W.B} [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]
  {R : Type} {z : Table W T R} {a n}
  {m : (z.lineup a n).Seal} {e : Exhibit (z.lineup a n) m}

theorem Coastal.light_of_reinforced (c : e.Coastal)
    (le : z.level.H ≤ (gal W T).H) (sub : (level W T).H ≤ (gal W T).H)
    (reinforced : (pit W T).Reinforcement W.gears z.watch.box W.f.tuner
      (Sub.inclusion (T.atLevel_anti sub) : (gal W T).unary.Emb (level W T).unary))
    (ord : a.Ordinary) (J : S.Leg → Bool) {f : Face} {X : Col → S.clock.Color}
    (short : ∀ d, (Style.mk a J).Short (z.donor d).p f X)
    (x : e.s.I → ℤ) (y) (hy : y ∈ e.market) :
    (z.lineup a n).Light f X (e.point x) y := by
  obtain ⟨pose, str, book⟩ := c.pylon ord J f X short x y hy
  choose pool step reads using book
  obtain ⟨D, reinforce⟩ := reinforced
  obtain ⟨s, plays⟩ := reinforce pool step
  let L := z.lineup a n
  let i : (gal W T).unary.Emb z.level.unary := Sub.inclusion (T.atLevel_anti le)
  have sees : ∀ d, L.Sees f X (e.point x) y (push s.toBroadcast i) d := by
    intro d
    refine ⟨pose d, (str d).1, (str d).2, D, ?_⟩
    -- `plays` gives the screen for the smaller-system mission. The mission in `plays`
    -- factors through the watch mic (definitional equality here).
    refine screen_push _ (Mission.valid_stationary ..) _ _ _ _ ?_
    let v := z.watch.mic (z.entry d)
    let t := L.t X d
    let : Subsingleton (Eval v.C) := (z.entry d).o.scalar
    have play := plays v (z.watch.has _) (Mission.stationary v.r.still t)
      (fun _ _ => pose d) (Mission.valid_stationary ..) (fun _ => rfl)
      (fun b τ => Filter.Eventually.of_forall (fun _ => reads b τ d))
    exact play.screen
  exact fun d1 d2 => ⟨_, _, sees d1, sees d2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit
