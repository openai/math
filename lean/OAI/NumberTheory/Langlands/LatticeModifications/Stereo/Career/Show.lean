module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Film

/-!
# The wage earned on stage

Premises for earning Stereo invoices by going to actual halls:
era film (can be resampled to rows), data of an acting terrain,
coupon performance on every eligible buoy. At growing actual widths
we also ask for resolution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {U : UFrame I}

namespace Career
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (K : Career s U (fun _ => o.sys))

abbrev still (i : I) (A : Tokens) (X : B.N.op) : Sight s o.sys :=
  ⟨(K.studio i).x, (K.studio i).v, K.m i, A, X⟩

abbrev Film (w : I → ℝ) :=
  ∀ i A X, (K.still i A X).Film (w i)

abbrev footage {w} (f : K.Film w) (t : Buoy I B.N.op) :
    Actual.Films (K.radio t) w :=
  fun i => f i _ _

variable [VelocityKit.{0}]
    (T : I → Terrain l (fun _ => a)) (b : Banner l a)

abbrev offer (t : Sticker I) := prospectus o b T (K.note b.x b.z t)

abbrev Takes (t : Sticker I) (Ω) (p : K.Issue t) :=
  (K.offer T b t).Earns U Ω p

variable [Serre.Available.{0}]
    {w : I → ℝ} (f : K.Film w)
    (wide : Qty → Prop) (μ : Qty → ℝ) (k : K.Draft)

def Shows : Prop :=
  ∀ (t : Buoy I B.N.op), wide t.fare → t.Valid K.lot →
    ∃ m, Actual.Films.Plays (K.footage f t) U (K.offer T b t.toSticker)
      (μ t.fare) m (k.k t)


structure Engages : Prop where
  runs : K.Runs
  shows : K.Shows T b f wide μ k
  high : Tendsto w U.f atTop
  redeemed {t} : K.Covers wide t → (K.offer T b t).Redeemed U (μ t.fare)

variable {K T b f wide μ k}

theorem Engages.says (h : K.Engages T b f wide μ k) {t : Buoy I B.N.op}
    (d : wide t.fare) (vt : t.Valid K.lot) (p : Plaque S → K.Issue t.toSticker)
    (a : ∀ Ω, K.Takes T b t.toSticker Ω (p Ω)) :
    (K.radio t).Says U p (k.k t) := by
  have := h.runs.ci
  obtain ⟨_,r⟩ := h.shows t d vt
  exact r.says h.high (h.redeemed ⟨d, vt.focal⟩) a

theorem Shows.mono (h : K.Shows T b f wide μ k) {thin : Qty → Prop}
    (e : ∀ x, thin x → wide x) : K.Shows T b f thin μ k :=
  fun t d => h t (e _ d)

theorem Engages.mono (h : K.Engages T b f wide μ k) {thin : Qty → Prop}
    (e : ∀ x, thin x → wide x) : K.Engages T b f thin μ k :=
  ⟨h.runs,h.shows.mono e,h.high,fun c => h.redeemed ⟨e _ c.1,c.2⟩⟩

end Career


end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
