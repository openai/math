module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Aroma
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Sticker-level approximation invariance

To find the unary stamp, the latch needn't literally garnish from
the outset. A flush wheel approximation that does suffices. Indeed
garnishes with arbitrary holding batteries don't blow up the
approximation error, by the marker mass calibration.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


section Metric
omit [GenericKit] [VelocityKit]

private lemma aggregate {M : Machine I} (p : Lamps M) (b : Batch M.N)
    (u v : Sides p b) (ok : HasRoom U p b)
    (h : Tendsto (fun i => rdist (u i) (v i)) U.f (𝓝 0)) :
    morsel U p u = morsel U p v := by
  let t : Table I := ⟨U,fun i => (p i).H,glow p b⟩
  show t.vote u = t.vote v
  exact dist_eq_zero.mp (tendsto_nhds_unique (t.resonance ok u v) h)

omit [Serre.Available] in
lemma wr_dist {B : Bench} (p : Lamp B)
    (fit : p.eye.Fitted) (h : p.eye.Rich) {X} (u v : p.Cut X) (Y) :
    rdist (p.wr u Y) (p.wr v Y) = rdist u v * B.rank Y := by
  have g (x : p.Cut X) :
      rk (fit.port.cyl Y x) = rk x * B.rank Y := by
    rw [← fit.rank]
    exact fit.port.sz x Y
  have e (x y : p.Cut X) :
      gap (p.wr x Y) (p.wr y Y) = gap x y * B.rank Y := by

    have f : fit.port.cyl Y (x ⊓ y) = fit.port.cyl Y x ⊓ fit.port.cyl Y y :=
      fit.port.ten.cyl_inf Y (fit.port.tag x) (fit.port.tag y)
    rw [wr_cyl p fit h,wr_cyl p fit h,gap,gap,← f,g,g,sub_mul]
  rw [rdist,rdist,e,e,add_mul]

lemma Flask.shadow {M : Machine I} {p : Lamps M} {r : Portion U p}
    {q A} {u v : Dip p A} (h : Flask r q A u)
    (fit : ∀ i, (p i).eye.Fitted) (rich : ∀ i, (p i).eye.Rich)
    (m : I → ℝ) (pos : ∀ᶠ i in U.f, 0 < m i)
    (near : Tendsto (fun i => rdist (u i) (v i) / m i) U.f (𝓝 0))
    (cal : ∀ E, HasRoom U p (.word A E) →
      ∃ c, Tendsto (fun i => (M.bench i).rank (E i) * m i) U.f (𝓝 c)) :
    Flask r q A v := by
  intro E ok
  obtain ⟨_,eq⟩ := cal E ok
  rw [← h E ok]
  symm
  apply aggregate _ _ _ _ ok
  have z := near.mul eq
  rw [zero_mul] at z
  refine squeeze_zero' (.of_forall fun _ => rdist_nonneg ..) ?_ z
  filter_upwards [pos] with i g
  rw [mul_comm _ (m i), ← mul_assoc,div_mul_cancel₀ _ g.ne', ← wr_dist _ (fit i) (rich i)]
  exact Mor.dist_push_le ..

end Metric

/-- A unary portion paid by stamp approximations. -/
def Mist (R : Rig s o l) (x : Slab o l a U) (g : Dial l a)
    (W : I → ℝ) (axis : Face) (high : Qty → Prop) {j}
    (f : Fleck (venues x.T) j) (u : ℝ) (v : Portion U (R.fire x g W)) :=
  ∀ {k : Sticker I}, k.Focal (x.m.station U axis) → high k.fare → ∀ X,
    ∃ w : (scent R x g W k X).WheelCut, Flask v k.fare k.bag w ∧
      (scent R x g W k X).Flush U ((x.m.station U axis).unit k.mark) w
        (fig R x g W k X f u)

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)


lemma Mist.fragrant (hw : Hardware D R) (meter : x.Meter (B.fuel S))
    (fest : Festival R x g W) {axis} (side : Side g axis)
    {high j} {f : Fleck (venues x.T) j} {u : ℝ} {v}
    (h : Mist R x g W axis high f u v) :
    Fragrant R x g W axis high f u v := by
  intro k focal wide X
  let z := scent R x g W k X
  let m := (x.m.station U axis).unit k.mark
  obtain ⟨w,flask,flush⟩ := h focal wide X
  have pay : z.PayBasis U x.T m := meter focal.toLit
  have film : z.Filmable U W :=
    fest.running.mono fun _ h => ⟨_, hw.exposes _ _ _ _ h⟩

  have ex : z.Exposed U W := by
    apply film.expose
    filter_upwards [(fest.crew side).runs.sound, focal.allowed.valid, focal.plain]
      with i sd sub pl using ⟨hw.ready,hw.keyed,sd,hw.written _ sd,sub,pl⟩
  have primed : Primed U (R.button W) (fun _ => S.clock.totalDim) axis x.m := by
    rcases side with rfl | rfl | rfl
    exact fest.ready.xy
    exact fest.ready.l
    exact fest.ready.r
  obtain ⟨_,cal,_⟩ := primed.calories
  exact ⟨flush.clear ex pay,
    flask.shadow (fun i => (R.actor.socket (R.win.view (W i))).fit)
      (fun i => (R.actor.a.backlit (R.win.view (W i))).rich)
      m pay.pos (flush.dist ex.epi (pay.pos.mono fun _ => le_of_lt))
      (fun E => (stickHas E cal focal.toLit).mp)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
