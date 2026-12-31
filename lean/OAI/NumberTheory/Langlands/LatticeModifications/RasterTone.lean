module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Raster
public import OAI.NumberTheory.Langlands.LatticeModifications.Pale

/-!
# Detector invariant of ordinary-side convention
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Point Terrain _root_.Filter

namespace Terrain
open Supply Rates

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {T : Terrain l y} {f : Face} {m : Micro} {w : Stock m}

private lemma haze (c : T.Center f) (q : Shot S f w) b cap L k :
    q.Hazy (o := o) (T := T.pale) c b cap L k =
      q.Hazy (o := o) c b cap L k := by
  unfold Shot.Hazy NetCmd.Hot NetCmd.net
  apply propext
  apply forall_congr'
  intro i
  rw [pale_film]

set_option backward.isDefEq.respectTransparency.types false in
lemma pale_acts (c : T.Center f) (q : Point.Request S f w) t (a : Optic o S w) :
    q.Acts (T := T.pale) t c a = q.Acts t c a := by
  cases q <;> simp only [Point.Request.Acts, haze]

lemma pale_show (c : T.Center f) (g : Gallery S f w) t (a : Optic o S w) :
    g.Shows (T := T.pale) t c a = g.Shows t c a := by
  simp only [Gallery.Shows,pale_acts]

lemma pale_prudent (c : T.Center f) (g : Gallery S f w) t (a : Optic o S w) :
    g.Prudent (T := T.pale) t c a = g.Prudent t c a := by
  simp only [Gallery.Prudent,pale_acts]

end Terrain

namespace Notary.Claim

open Point Terrain _root_.Filter _root_.Topology Supply

variable {I F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  {p : Claim S T} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges} {f : Face}

omit [VelocityKit] in
lemma Focus.pale (h : p.Focus U f) : p.pale.Focus U f :=
  ⟨h.ci,h.pos,h.slots,h.works,h.ordinary,h.climate.pale,h.fits.pale,h.native,h.light,h.hub⟩

omit [VelocityKit] in
lemma Focus.tinted (h : p.Focus U f) : p.pale.Pale :=
  ⟨fun _ e => pale_false (e ▸ h.ordinary),fun _ _ e => pale_false (e ▸ h.ordinary)⟩

omit [VelocityKit] in
lemma Focus.live (h : p.Focus U f) (R : p.Detector U z A f) :
    p.run.Live U p.limit z R.hull :=
  ⟨h.works,h.climate.valid
    ⟨(R.D.hull_face.trans R.face).le,R.w.flight.reindex (p.run.down U)⟩⟩

namespace Detector

variable (R : p.pale.Detector U z A f) {δ : p.run.Log → Offset S.n F}

def tinted : p.Detector U z A f where
  D := R.D
  w := R.w
  face := R.face
  count := R.count
  slots := R.slots
  G := R.G

lemma plays {a} (h : R.tinted.Plays δ a) : R.Plays δ a := by
  refine h.mono ?_
  rintro j ⟨c,hc,hp,hs⟩
  exact ⟨c,hc,(pale_prudent c _ _ _).mpr hp,(pale_show c _ _ _).mpr hs⟩


lemma tinted_prize (x) : R.Prize x = R.tinted.Prize x := by
  let fill (cut : ∀ i : p.run.Log, (p.run.site i).venue.Pose R.hull.slots →
        p.o.Cuts S (R.hull.withZoom (z i.1))) :
      Capsule (fun _ => p.o.C) ((p.run.land p.limit z).poses R.hull) :=
    { p.run.cap p.limit z R.hull with cut }
  have : (p.pale.run.land p.pale.limit z).Allows R.hull =
      (p.run.land p.limit z).Allows R.hull := by
    funext n i y
    exact propext ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
  exact congrArg₂ (fun c ok => (fill c).Award (p.run.during U) ok
    (p.limit.sched.harvest R.hull) x) (pale_cut z R.hull p) this

lemma unpale (k : p.Focus U f) {z₀ η} (g : R.Green δ z₀ η) :
    R.tinted.Green δ z₀ η where
  live := k.live R.tinted
  pos := k.pos
  lit := g.lit
  prize := let ⟨x,h⟩ := g.prize; ⟨x,(R.tinted_prize x).mp h⟩
  fits := g.fits
  thin := g.thin
  expose {x a} hx ha := by
    have : R.tinted.job = R.job := (pale_job z R.hull p).symm
    rw [this]
    exact g.expose ((R.tinted_prize _).mpr hx) (R.plays ha)

end Detector
end Notary.Claim

end OAI.NumberTheory.Langlands.LatticeModifications
