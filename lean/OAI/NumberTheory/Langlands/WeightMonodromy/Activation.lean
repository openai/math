module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Meter
public import OAI.NumberTheory.Langlands.WeightMonodromy.Geometry
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Regions
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Center

/-!
# Finite slots: activation rules

Interface to common laws of finite jets for Paper 7 tests-interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN Analysis.Langlands.Square MT NumberField

variable {K : GField} {p : ℕ} [Fact p.Prime]

namespace Slots

/-- Hypothesis on bands, shares and temperatures for one multiplication step.
It guarantees that at every share decomposition of a momentum on the output band
in the output sector, we land back in both input bands and have enough total energy.
We use geometry forcing both shares strictly positive. -/
def Charge {G : Type} (J₁ J₂ J : Band G) (s₁ s₂ s : Set Angle)
    (n : ℕ) (t₁ t₂ t : ℕ → ℝ) : Prop :=
  ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s, ∀ u v : ℝ,
    0 ≤ u → 0 ≤ v → u + v = 1 → u*a.2 + v*b.2 = c.2 →
      0 < u ∧ 0 < v ∧
      (∀ r g, (r,g) ∈ J →
        (r - Real.log u,g) ∈ J₁ ∧ (r - Real.log v,g) ∈ J₂) ∧
      (∀ j₁ j₂ j, j₁ + j₂ ≤ j → j < n →
        t j ≤ u*t₁ j₁ + v*t₂ j₂)

/-- Slot laws at any label field, including binary activation.
Both true-size and zoomed slots. -/
structure Active (B : Bank) (S : Slots B.geo K) (σ : K →+* Cp p) : Prop
    extends Geometry S σ where
  lit (J) {s} (hs : MeasurableSet s) (n h) :
    Echo.Lit B (S.box J s n h) s (max h 0)
  binary {i : Face} {J₁ J₂ J : Band K.G} {s₁ s₂ s}
    (hs₁ : Sector i s₁) (hs₂ : Sector i s₂) (hs : Sector i s)
    (short : J.span ≤ Real.log p) (clean : Clean K σ J)
    {n : ℕ} {t₁ t₂ t : ℕ → ℝ}
    (ha₁ : AntitoneOn t₁ (Set.Iio n)) (ha₂ : AntitoneOn t₂ (Set.Iio n))
    (pay : Charge J₁ J₂ J s₁ s₂ s n t₁ t₂ t)
    {m : Model B} {x y : Ω → 𝓞 K}
    (tx : m.TypeOn s₁ x) (ty : m.TypeOn s₂ y)
    (rx : m.Ear (S.step J₁ s₁ n t₁) x)
    (ry : m.Ear (S.step J₂ s₂ n t₂) y) :
    m.Ear (S.step J s n t) (fun w => x w * y w)

/-- Right part at index j in the high argument, x affine coordinate. -/
def suffix (i : Face) (x : Angle → ℝ) (k j : ℕ) : Cut :=
  {a ∈ face i | 1/2 - j/(16*k : ℝ) ≤ x a}

/-- Geometry in the high argument. -/
structure Polar (i : Face) (drive home : Cut) (x : Angle → ℝ) (D : ℝ) : Prop where
  affine : ∃ b c, ∀ a : Angle, x a = b*a.2 + c
  D_ge : 1 ≤ D
  bound : ∀ a ∈ face i, x a ≤ D
  far : ∃ a ∈ face i, 1/2 ≤ x a
  drive_sector : Sector i drive
  home_sector : Sector i home
  drive_coord : ∀ a ∈ drive, |x a + 1| ≤ 0.01
  home_coord : ∀ a ∈ home, |x a| ≤ 0.01

/-- Band on all labels corresponding to radii in (r,R]. -/
def radial {G : Type} (r R : ℝ) : Band G := .Ico (-Real.log R) (-Real.log r)

/-- High activation at rational slots. -/
structure High (B : Bank) (S : Slots B.geo ⊥) : Prop where
  activate {i : Face} {drive home x D} (polar : Polar i drive home x D)
    {k : ℕ} (hk : 1000 ≤ k) {d : ℕ} (hd : d ≤ 4*k) (hd' : k ≤ d)
    {H r G : ℝ} (hH : 0 < H) (hr : 0 < r) (hG : 1000*D*H ≤ G)
    {m : Model B} {M V : Ω → 𝓞 (⊥ : GField)} {L : ℕ → Ω → 𝓞 (⊥ : GField)}
    (hM : m.TypeOn drive M) (hV : m.TypeOn drive V)
    (marker : m.Ear (S.box (radial (r / (10^6*(k:ℝ))) (6*r)) drive 1 (100*(k:ℝ)^3*H)) M)
    (terms : ∀ j ≤ d, m.TypeOn (suffix i x k j) (L j))
    (guards : ∀ j, 1 ≤ j → j ≤ d →
      m.Tap (patch (suffix i x k j) G) (Pulse.center M L j)) :
    m.Ear (S.box (radial r (2*r)) home k H) (Pulse.center M L d * V)

end Slots

namespace Jets

/-- Universal slot laws. -/
structure Ready (B : Bank) (D : Jets B.geo p) : Prop where
  active (K : GField) (σ : K →+* Cp p) : Slots.Active B (D.slots K σ) σ
  high (σ : (⊥ : GField) →+* Cp p) : Slots.High B (D.slots ⊥ σ)
  cast : D.OverRat

end Jets

end OAI.NumberTheory.Langlands.WeightMonodromy
