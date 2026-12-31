module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Patio
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flavor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

@[expose] public section
noncomputable section

/-!
# Wet rays
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Tide

variable {F : Face} {p : Bay F} {k : ℚ}

lemma aim_add (h : p.Sound) {x b y d}
    (a : Aim p.Wide p k x b) (e : XP.Live F k y d) :
    Aim p.Wide p k (x+y) (b+d) :=
  a.advance (bay_add h a.wide e.white.supports e.white.nonneg) e.nonneg e.le

lemma aim_tall (h : p.Sound) (pos : 0 < k)
    {W : Qty → ℚ → Prop}
    (r : ∀ {x b}, Aim p.Wide p k x b → W x b) :
    Tall F { XP.head F k with live := W } (XP.Live F k) id := by
  have v := XP.head_valid ⟨_,h.mem⟩ pos
  obtain ⟨_,w⟩ := (sector h).start
  have a := Aim.free w h pos w.1.nonneg w.2
  exact Tall.narrow v (Tall.of_live v fun _ _ e => ⟨_,e,rfl⟩) w.1.supports
    (fun _ _ e => r (aim_add h a e))

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

/-!
# Brass

A paid patio. Mobility. The same hard paths preserve
the peel credit: at **each** swarm vertex a flavor on the paid lane
supplies the charge and sends at fixed projected width.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face} {u : Twin}
variable {p : x.Buttons} {s : ℕ → ℕ}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace PaidPlan

variable {wide : Qty → Prop} {r : Recipe U (x.lamp m) Z}
variable {b : Bay F} {d : Bay G} {τ : XP.Narrow x} {k : ℚ}

abbrev paste (m : T.Records) (U : UFrame I) (F : Face) (τ : XP.Narrow x) (k : ℚ) (g : ℚ) :=
  ((τ.office F k m).duo.hi g).salad U

structure Brass (p : x.Buttons) (s : ℕ → ℕ) (m : T.Records)
    (H : Face) (wide : Qty → Prop) (r : Recipe U (x.lamp m) Z)
    (b : Bay F) (d : Bay G) (τ : XP.Narrow x) (k : ℚ) : Prop
    extends Patio U p s m H wide b d where
  toss : Toss m H r wide
  funds : ∃ i, τ.Funds U F k m p s i
  seats : Wage.Seats (m.station U H) (wage m wide b τ k r)
  uniform : Wage.Uniform (m.station U H) (wage m wide b τ k r)
  even : Wage.Even (m.station U H) (wage m wide b τ k r)
  peel : Peeler (m.station U H) (x.lamp m) (lane b) (lane d)
  flavor {y g} : Aim wide b k y g → ∃ c,
    Flavor ((m.station U H).onSlots (lane b)) (paste m U F τ k g) (y.onSlots (lane b)) c

namespace Brass
variable (h : Brass p s m H wide r b d τ k)
include h

local notation "W" => wage m wide b τ k r
local notation "S" => m.station U H

lemma pos : 0 < k := h.funds.choose_spec.lit.pos

lemma tandem {y} {a : Batch (x.machine m).N} (e : Swarm S y a) :
    Tandem S (x.lamp m) (lane b) (lane d) y a :=
  h.joint.calories.choose_spec.1.tandem e _ _

lemma push {y g a c i} (pose : (W).pose y g)
    (path : Reel.Path S (x.lamp m) y a c i) :
    i.hom.push ((W).cut y g a) = (W).cut y g c := by
  refine path.push _ ?_
  rintro _ _ u v j ⟨f,eq,-⟩
  rw [← eq]
  have U := h.tandem u
  have V := h.tandem v
  exact h.peel.peelIso U V
    ((h.flavor pose).choose_spec.iso (h.peel.swarm U) (h.peel.swarm V))
    f (by rw [eq]; exact j.hom_isIso)


variable [Crosswind] [Haul.Ready]

lemma swing : Wage.Swing S (x.viewer m) W :=
  ⟨backed_ci h.joint,h.seats,reel h.joint,fun pose A B path =>
    ⟨h.seats.full pose A,h.seats.full pose B,IsoA.hom_isIso _,
      h.toss pose.1 A B path,h.push pose path⟩⟩

lemma standing : Wage.Standing S (x.viewer m) W :=
  ⟨h.swing.ci,h.seats,h.even,h.swing.reel.toStill⟩

end Brass

/-!
# Alignment bell

The synchronous peek at a static-plus-dynamic stage produces a total
swarm. Projecting its width recovers both widths. Thus peel via unary
meal isos in wet coverage, and by static projected width alone in dry.
-/

omit [Serre.Available] in
private lemma slot_swarm {y} {a : Batch (x.machine m).N}
    {L} (e : H.onSlots L = F) (h : Swarm (m.station U F) y a) :
    Swarm ((m.station U H).onSlots L) y a := by
  subst F
  obtain ⟨⟨⟨_,N,t⟩,g,j⟩,w,k⟩ := h
  exact ⟨⟨⟨_, { N with },t⟩,g,j⟩,w,k⟩

namespace Brass
variable (h : Brass p s m H wide r b d τ k)
include h

local notation "W" => wage m wide b τ k r
local notation "S" => m.station U H

private lemma peek {D : Type} {j : Ambo (x.machine m) D} {Y : Face}
    (g : j.Plays (m.station U Y) S) {q : Sheet (x.machine m).N D}
    (mr : Marked (m.station U Y) j.stamp.mark q) (w : Y.White q.tag.width) :
    Tandem S (x.lamp m) (lane b) (lane d) (j.watch.width q.tag.width) (j.watch.box q.box) := by
  apply h.tandem
  exact (g.swell ⟨mr.resetYaw (),w,mr.hasMass.choose_spec⟩).swarm le_rfl

variable {t : Stamp (x.machine m)} {y : Qty} {a : Batch (x.machine m).N}
variable {dir : Bool} {v : I → Qty} {c : ℝ} {l : I → Marker}
local notation "E" => τ.decree U F k m
local notation "O" => τ.office F k m

lemma wet_cover (wy : d.Wide y)
    (play : (Ambo.pair t dir y a v c l (id : ℚ → ℚ)).Plays (m.station U F) S)
    {R} :
    (Ambo.pair t dir y a v c l id).Covers (rerole E R) O W := by
  let j := Ambo.pair t dir y a v c l (id : ℚ → ℚ)
  refine .aligned ?_
  intro p q u e eq f iso
  have xx : XP.Live F k p.tag.width p.tag.yaw := u.2.1
  have qx : XP.Live F k q.tag.width q.tag.yaw := e.2.1
  have target := h.peek play e.1 qx.white
  have z : Swell (x.machine m) (m.station U F) p.tag.width p.box p.tag.year t.mark _ :=
    ⟨u.1.resetYaw (),xx.white,u.1.hasMass.choose_spec⟩
  have tag : (j.watch.width q.tag.width).onSlots (lane b) = p.tag.width := by
    rw [eq]
    change Qty.onSlots ((Watch.pair ..).width _) _ = _
    rw [watch_width,h.av.sum_proj qx.white.supports wy.1.supports]
  have swarm : Swarm ((S).onSlots (lane b))
      ((j.watch.width q.tag.width).onSlots (lane b)) p.box := by
    rw [tag]
    exact slot_swarm h.av.fx (z.swarm le_rfl)
  have flavor := (h.flavor e.2.2).choose_spec
  have key := h.peel.peel_via flavor swarm target f iso
  change (mealMap _ _ _).push (paste m U F τ k p.tag.yaw p.tag.width p.box) = _
  rw [← tag,eq]
  exact key

lemma dry_cover (wy : b.Wide y) {fee : ℚ}
    (play : (Ambo.pair t dir y a v c l (fun _ : Idle => fee)).Plays (m.station U G) S)
    {R} (g : Guardian (rerole (x.edict m U G) R) (engine x m G)) :
    (Ambo.pair t dir y a v c l (fun _ => fee)).Covers (rerole (x.edict m U G) R)
      (engine x m G) W := by
  let j := Ambo.pair t dir y a v c l (fun _ : Idle => fee)
  have proj {z} (wx : G.White z) : (j.watch.width z).onSlots (lane b) = y := by
    change Qty.onSlots ((Watch.pair ..).width _) _ = _
    rw [watch_width,add_comm,h.av.sum_proj wy.1.supports wx.supports]
  refine .frozen (fun u => g.tip_top ⟨u.lit.1,u.2.1⟩ (Subsingleton.elim ..)) ?_
  intro p q u e
  have l := h.peek play u.1 u.2.1
  have r := h.peek play e.1 e.2.1
  apply h.peel.peelSends (r := paste m U F τ k fee) (t := paste m U F τ k fee) l r
  have eq := (proj u.2.1).trans (proj e.2.1).symm
  have w := h.peel.swarm r
  rw [← eq] at w ⊢
  exact (h.flavor u.2.2).choose_spec.sends (h.peel.swarm l) w

end Brass
end PaidPlan
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
