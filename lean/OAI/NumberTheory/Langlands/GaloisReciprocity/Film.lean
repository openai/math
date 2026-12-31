module

public import OAI.NumberTheory.Langlands.Fit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint.PaintChecks
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Catalog

/-!
# Venue films, budgets and profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {L : ℝ} {f : Fixture L}

structure Film (v : Venue f) (σ : Roster) (t : Terrain) where
  T : ETape v.B.P L
  g : Paint σ t T
  valid : T.Valid

inductive Readout (σ : Roster) (t : Terrain)
| gen {a} : PPTerm σ.V a → Readout σ t
| joint : t.good → ∀ {a}, PPTerm σ.Local a → Readout σ t

/-- Normalized rank profile. Window starts at zero. Duration argument
(irrelevant for generic); intended positive. -/
abbrev FilmScreen (σ : Roster) (t : Terrain) (L : ℝ) :=
  Readout σ t → t.Frame L → ℝ → ℝ

variable {σ : Roster} {t : Terrain} {v : Venue f}

namespace Film

variable (x : Film v σ t)

abbrev mass := x.T.mult
abbrev Hot := x.g.Warm .full
def Record := x.g.record .full

lemma pos : 0 < x.mass := x.valid.mult_pos

lemma funded (h : x.Hot) : Roster.Funded x.Record :=
  Paint.Warm.funded h

def profile : FilmScreen σ t L
  | .gen e, B, _ => rk (x.g.gen B 0 e) / (x.mass * B.val.mass)
  | .joint p e, B, d =>
    (v.B.P.place p).len (x.g.joint B 0 p 0 d e).obj / (d * (x.mass * B.val.mass))

lemma rank (B : t.Frame L) {a} (e : PPTerm σ.V a) (d) :
    rk (x.g.gen B 0 e) = x.profile (.gen e) B d * (x.mass * B.val.mass) :=
  (div_mul_cancel₀ _ (mul_pos x.pos B.val.mass_pos).ne').symm

lemma len (B : t.Frame L) (p) {a} (e : PPTerm σ.Local a) {d} (hd : 0 < d) :
    (v.B.P.place p.val).len (x.g.joint B 0 p 0 d e).obj =
      x.profile (.joint p e) B d * (d * (x.mass * B.val.mass)) :=
  (div_mul_cancel₀ _ (mul_pos hd (mul_pos x.pos B.val.mass_pos)).ne').symm

lemma blank (v : Venue f) (σ : Roster) (t : Terrain) :
    ∃ x : Film v σ t, x.mass = 1 := by
  obtain ⟨T,h⟩ := v.anchor
  let g : Paint σ t T :=
    ⟨fun _ _ _ => ⊥, fun _ _ _ _ _ _ _ => ⊥⟩
  exact ⟨⟨T,g,h.valid⟩, h.one⟩

def pull {τ : Roster} (u : τ.Map σ) : Film v τ t :=
  ⟨x.T, x.g.pull u, x.valid⟩

lemma hot_pull {τ : Roster} (u : τ.Map σ) (h : x.Hot) : (x.pull u).Hot :=
  Paint.Warm.pull u h

lemma record_pull {τ : Roster} (u : τ.Map σ) :
    (x.pull u).Record = u.check ⁻¹' x.Record :=
  Paint.record_pull ..

end Film

namespace Venue

def catalog (v : Venue f) (t : Terrain) : Catalog t where
  has {σ} s := ∃ x : Film v σ t, x.Hot ∧ s ⊆ x.Record

lemma laws (v : Venue f) (t : Terrain) : (v.catalog t).Laws where
  mono e := by
    rintro ⟨x,hx,h⟩
    exact ⟨x,hx,e.trans h⟩
  pull u := by
    rintro _ ⟨x,hx,h⟩
    refine ⟨x.pull u, x.hot_pull u hx, ?_⟩
    rw [x.record_pull]; exact Set.preimage_mono h
  funds := by
    rintro _ _ ⟨x,hx,h⟩
    exact ⟨x.Record, h, x.funded hx, x, hx, Set.Subset.rfl⟩

end Venue

namespace Terrain.Frame

/-- Same frequency, age shrunk by positive factor k. -/
def shrink (B : t.Frame L) (k : ℝ) (hk : 0 < k) : t.Frame L :=
  ⟨⟨B.val.band, k * B.val.age, mul_pos hk B.val.pos⟩, B.property⟩

/-- Frequency shifted by u, age shrunk to match original local scale. -/
def slide (B : t.Frame L) (u : ℝ) : t.Frame L :=
  ⟨⟨B.val.band.shift u, Real.exp (-u) * B.val.age,
    mul_pos (Real.exp_pos _) B.val.pos⟩, by
      change (B.val.band.shift u).len < _
      simpa using B.property⟩

end Terrain.Frame

open Filter
open scoped Topology

/-- Record-budget witnesses along a filter. -/
def FundedAlong {I : Type} (l : Filter I) (s : I → Set (σ.Check t)) : Prop :=
  Roster.Funded {p | ∀ᶠ i in l, p ∈ s i}

/-- Operations on film profiles. All transport maintains budgets
and existing record (including generic/joint rank tests and switches). -/
structure Studio (f : Fixture L) (t : Terrain) : Prop where
  amplify {v : Venue f} {σ : Roster} (x : Film v σ t) (h : x.Hot) {a : ℝ} (ha : 0 < a) :
    ∃ y : Film v σ t, y.Hot ∧ x.Record ⊆ y.Record ∧ y.mass = a ∧
      ∀ e B d, 0 < d → y.profile e B d = x.profile e B d
  slide {v : Venue f} {σ : Roster} (x : Film v σ t) (h : x.Hot) (u : ℝ) :
    ∃ y : Film v σ t, y.Hot ∧ x.Record ⊆ y.Record ∧
      ∀ e B d, 0 < d → y.profile e B d = x.profile e (Terrain.Frame.slide B u) d
  pair {v : Venue f} {σ : Roster} (x y : Film v σ t) (hx : x.Hot) (hy : y.Hot) :
    ∃ z : Film v σ t, z.Hot ∧ x.Record ∩ y.Record ⊆ z.Record ∧
      z.mass = x.mass + y.mass ∧
      ∀ e B d, 0 < d →
        z.profile e B d * z.mass = x.profile e B d * x.mass + y.profile e B d * y.mass
  shrink (v : Venue f) {k : ℝ} (hk : 0 < k) :
    ∃ v' : Venue f, ∀ {σ} (x : Film v σ t), x.Hot →
      ∃ y : Film v' σ t, y.Hot ∧ x.Record ⊆ y.Record ∧
        ∀ e B d, 0 < d → y.profile e B d =
          x.profile e (Terrain.Frame.shrink B k hk) (k * d)
  limit {I : Type} (U : UFrame I) [U.CI] (v : I → Venue f) :
    ∃ v' : Venue f, ∀ {σ} (x : ∀ i, Film (v i) σ t),
      (∀ᶠ i in U.f, (x i).Hot) →
      FundedAlong U.f (fun i => (x i).Record) →
      ∃ y : Film v' σ t, y.Hot ∧ {p | ∀ᶠ i in U.f, p ∈ (x i).Record} ⊆ y.Record ∧
        ∀ e B d, 0 < d →
          Tendsto (fun i => (x i).profile e B d) U.f (𝓝 (y.profile e B d))

class FitKit : Prop where
  array {L : ℝ} (B : Base) [B.Valid] (T : ETape B.P L) :
    T.Valid → Fits T

end OAI.NumberTheory.Langlands.GaloisReciprocity
