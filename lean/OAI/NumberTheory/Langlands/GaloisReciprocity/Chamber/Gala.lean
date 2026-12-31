module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Podium
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Patch
import OAI.NumberTheory.Langlands.Swizzle

/-! Dry and wet podiums, and their accesses on baking. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}
variable {ι : Type} [Finite ι] (z : Choir m s ι)

namespace Choir

variable (j : I → ℕ)

abbrev ap := (z.recipe j).aperture

abbrev dry (X : Crumb) : Podium z where
  pane i := (z.g i).Addr
  X := (z.recipe j).dStage X

abbrev wet (X : Crumb) (W : Window) : Podium z where
  pane i := (z.ap j X W i).Pane
  X := (z.recipe j).wStage X W

lemma ap_sound {W : Window} (hw : W.p ∈ z.S) (X) (i) :
    (z.ap j X W i).Sound W.p :=
  z.law.skyview i W (z.law.good i _ hw) _

lemma open_sky {p} (hp : p ∈ z.S) : openSky U z.g p :=
  .of_forall fun i => z.law.good i _ hp

lemma dry_warm (h : (z.recipe j).Warm) (X) :
    (z.dry j X).Warm :=
  ⟨h.dry X, h.dBound X⟩

lemma wet_warm (h : (z.recipe j).Warm) (X) {W : Window} (hw : W.p ∈ z.S) :
    (z.wet j X W).Warm :=
  ⟨h.wet _ _ (z.open_sky hw), h.wBound _ _ (z.open_sky hw)⟩

end Choir


open Fwd.Delivery

structure Gala (j : I → ℕ) (b : I → Bins) where
  center : s.Center j
  warm : (z.recipe j).Warm
  B : Base
  [valid : B.Valid]
  t : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape B.P crumb
  c : Cake (z.recipe j) t
  good : c.Valid b

attribute [instance] Gala.valid

lemma Choir.gala (h : Bake s z.g z.sky) {j} (hc : s.Center j) :
    ∀ᶠ b in Bins.many U, Nonempty (Gala z j b) := by
  have r := z.recipe_good hc
  filter_upwards [h.serve r] with b hb
  obtain ⟨B,v,t,c,g⟩ := hb
  exact ⟨{ center := hc, warm := h.warm r, B := B, t := t, c := c, good := g }⟩

namespace Gala

variable {z} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)
variable [Gr.VelocityKit]
variable {X : Crumb} {w : ℝ}

abbrev dry (fit : X.mass < w) :
    (z.dry j X).Screened (Cell a.t w X) b where
  a := a.c.dry w X
  warm := z.dry_warm j a.warm X
  tuned := a.good.dry fit
  turn g := (a.good.turnDry fit (z.rotation j g)).some
  static D d ap := by
    apply a.good.ready_static fit ap
    intro t
    obtain ⟨R,r⟩ := (z.dry j X).see_static D d t
    exact ⟨R, (a.warm.dry X).mono (fun i h => r i h.1)⟩


abbrev wet {W : Window} (hw : W.p ∈ z.S) (fit : X.mass < w) :
    (z.wet j X W).Screened (Bay a.t w X W.p W.a W.b) b where
  a := a.c.wet w X W
  warm := z.wet_warm j a.warm X hw
  tuned := a.good.wet fit (z.open_sky hw)
  turn g := (a.good.turnWet fit (z.open_sky hw) (z.rotation j g)).some
  static _ _ _ := Cake.ready_wet ..

lemma wet_ok {W : Window} (hw : W.p ∈ z.S) (fit : X.mass < w) (D) :
    (a.wet hw fit).voice.ok D := by
  intro _ _
  exact Cake.ready_wet ..

end Gala


/-! Lyrics, one tag per mesh address, read at any podium. -/
namespace Choir

abbrev Lyric := ∀ i, (z.g i).Addr → (z.flute i).Tag

variable (j : I → ℕ)

abbrev score (d : z.Lyric) : (z.recipe j).Script :=
  fun i k => (z.flute i).mount (d i k)

abbrev dEnd (X : Crumb) (d : z.Lyric) : (z.dry j X).b.End := d

def wEnd (X : Crumb) (W : Window) (l : ℤ) (d : z.Lyric) : (z.wet j X W).b.End :=
  fun i k => d i ((z.ap j X W i).addr l k)

/-- Criterion for audible and billable tags. -/
structure Sung (d : z.Lyric) : Prop where
  hum : ∀ᶠ i in U.f, ∀ k, Hum (d i k) 1
  stub (l t ε : ℝ) : 0 < l → 0 < ε → ∃ C > 0, ∀ X : Crumb, l ≤ X.band.len →
    (z.recipe j).Stub X (z.score j d) t ε C


variable {z j}

lemma Sung.dGauss {d} (h : z.Sung j d) (X) :
    (z.dry j X).b.Gauss (z.dEnd j X d) 1 :=
  ⟨_,tendsto_const_nhds, h.hum.mono fun _ k => ⟨zero_le_one, fun l => (k l).law⟩⟩

lemma Sung.wGauss {d} (h : z.Sung j d) (X W l) :
    (z.wet j X W).b.Gauss (z.wEnd j X W l d) 1 :=
  ⟨_,tendsto_const_nhds, h.hum.mono fun _ k => ⟨zero_le_one, fun _ => (k _).law⟩⟩

end Choir

lemma Podium.Warm.unit {p : Podium z} (h : p.Warm)
    {D : p.b.End} (g : p.b.Gauss D 1) : UnitNormal U (p.see D) := by
  simpa only [Real.toNNReal_one, UnitNormal] using h.law g

namespace Gala
variable {z} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)
variable {d : z.Lyric} (h : z.Sung j d)

include a h in
lemma d_unit (X) :
    UnitNormal U ((z.recipe j).dRead X (z.score j d)) :=
  (z.dry_warm j a.warm X).unit _ (h.dGauss X)

include a h in
lemma w_unit (X) {W : Window} (hw : W.p ∈ z.S) (l) :
    UnitNormal U ((z.recipe j).wRead X W l (z.score j d)) :=
  (z.wet_warm j a.warm X hw).unit _ (h.wGauss X W l)


variable [Gr.VelocityKit] {X : Crumb} {w : ℝ}

include h in
lemma ready (fit : X.mass < w) : a.c.Ready w X (z.score j d) := by
  apply a.good.ready_patch fit (a.d_unit h X)
  intro t δ hp
  obtain ⟨C,p,s⟩ := h.stub _ t _ X.band.len_pos hp
  exact ⟨C,p,_,a.d_unit h X,(dist_self _).le.trans hp.le,s X le_rfl⟩

include h in
lemma dry_ok (fit : X.mass < w) :
    (a.dry fit).voice.ok (z.dEnd j X d) := by
  intro _ _
  exact a.ready h fit

abbrev dOut (fit : X.mass < w) (d : z.Lyric) :=
  (a.dry fit).voice.out (z.dEnd j X d)

abbrev wOut (fit : X.mass < w) {W : Window} (hw : W.p ∈ z.S) (l : ℤ) (d : z.Lyric) :=
  (a.wet hw fit).voice.out (z.wEnd j X W l d)

include h

lemma level_d (fit : X.mass < w) (t) :
    a.c.DLevel w X (z.score j d) t ((a.dOut fit d).ge t) :=
  a.good.dryLevel fit (a.d_unit h X) (a.ready h fit) t

lemma level_w (fit : X.mass < w) {W : Window} (hw : W.p ∈ z.S) (l t) :
    (a.wOut fit hw l d).ge t = a.c.wLevel w X W l (z.score j d) t :=
  (a.good.wetLevel fit (z.open_sky hw) (a.w_unit h X hw l) t).symm


open ProbabilityTheory

lemma d_law (fit : X.mass < w) : (a.dOut fit d).law = gaussianReal 0 1 := by
  rw [dOut, (a.dry fit).voice.law (a.dry_ok h fit) (h.dGauss X), Real.toNNReal_one]

lemma w_law (fit : X.mass < w) {W : Window} (hw : W.p ∈ z.S) (l) :
    (a.wOut fit hw l d).law = gaussianReal 0 1 := by
  rw [wOut, (a.wet hw fit).voice.law (a.wet_ok hw fit _) (h.wGauss X W l), Real.toNNReal_one]

lemma ticket (t : ℝ) {ε l : ℝ} (he : 0 < ε) (hl : 0 < l) :
    ∃ K > 0, ∀ {w : ℝ} {X : Crumb} (fit : X.mass < w), l ≤ X.band.len →
      ∀ {W : Window} (hw : W.p ∈ z.S),
      ∃ V, Receipt a.t w X W.p W.a W.b ((a.dOut fit d).ge t).val
        ((a.wOut fit hw 0 d).ge t).val V (ε*X.mass) (K*tariff w X) := by
  obtain ⟨δ,hp,u⟩ := a.good.bill_patch t he
  obtain ⟨C,hc,s⟩ := h.stub l t δ hl hp
  refine ⟨a.c.factor C,a.good.factor hc,?_⟩
  intro w X fit len W hw
  have d' := a.d_unit h X
  have w' := a.w_unit h X hw 0
  exact u fit (z.open_sky hw) hc d' w' (a.ready h fit)
    ⟨d',(dist_self _).le.trans hp.le,s X len⟩
    ⟨w',(dist_self _).le.trans hp.le⟩

end Gala

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

