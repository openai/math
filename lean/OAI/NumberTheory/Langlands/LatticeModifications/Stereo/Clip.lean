module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample

/-!
Sampling inlay observations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}
  {A : Type} {D : UFrame A}
  {I' : A → Type} {U' : ∀ a, UFrame (I' a)}
  {J' : A → Type} {V' : ∀ a, UFrame (J' a)}

abbrev Career.row (K : Career s U W) (π : (D.bind U').Reindex U) (a) :
    Career s (U' a) (fun i => W (slice π a i)) :=
  ⟨fun i => K.studio (slice π a i), fun i => K.m (slice π a i), K.f⟩

variable [Serre.Available.{0}]

/-- Inlay settles on sampled rows, at indicated fees. -/
abbrev Career.Resampled (K : Career s U W)
    (π : (D.bind U').Reindex U) (wide : Qty → (A → Qty) → Prop)
    (x : K.Draft) (x' : ∀ a, (K.row π a).Draft) :=
  SampleSails (x := K.years) (m := K.m) (F := K.f) π wide x x'

/-- Eligible fees at which sampling used. -/
structure Progress (D : UFrame A) (f : Face) (q : Qty) (qs : A → Qty) : Prop where
  white : f.White q
  rows : ∀ᶠ a in D.f, f.White (qs a)
  approaches : Approaches D f qs q

def Career.Audible (K : Career s U W) (wide : Qty → Prop) (x : K.Draft) : Prop :=
  ∀ t : Buoy I B.N.op, wide t.fare → t.Valid K.lot →
    ∃ p, (K.radio t).Says U p (x.k t)

/-- Match between two stations through a branch. -/
structure Clip (K : Career s U W) (L : Career s V Y)
    (b : U.Branch V) (k : Tracks W Y)
    (wide : Qty → Prop) (x : K.Draft) (y : L.Draft) : Prop where
  left : K.Runs
  right : L.Runs
  escapes : Escapes K L b
  step : ∃ P : Projector K.lot L.lot b,
    ∃ h : Step K L P k, Sails h.plugged wide x y

/-- Branches and their tracks are related by reindexing. -/
structure Ricochet {i j : Type} {u : UFrame i} {v : UFrame j}
    (b : U.Branch V) (k : Tracks W Y)
    (f : i → I) (g : j → J)
    (b' : u.Branch v) (k' : Tracks (W ∘ f) (Y ∘ g)) : Prop where
  bridges : b.Bridges b' f g
  rel : ∀ᶠ n in u.f, ∀ {X p q}, (k (f n)).rel (X := X) p q → (k' n).rel p (fun m => q (g m))

variable [GenericKit.{0}] [VelocityKit.{0}]

lemma Career.Resonates.audible {K : Career s U W} {M} {wide μ x}
    (h : K.Resonates M wide μ x) : K.Audible wide x :=
  fun t d v => ⟨_, h.voices t d v _ (h.reads ⟨d,v.focal⟩)⟩

abbrev Career.Film.row {o : Outpost B} {K : Career s U (fun _ => o.sys)}
    {w : I → ℝ} (f : K.Film w) (π : (D.bind U').Reindex U) (a) :
    (K.row π a).Film (fun i => w (slice π a i)) :=
  fun i => f (slice π a i)

/-- Sampling principles. -/
structure Slide (s : g.Shop) : Prop where
  back
    {I J A : Type} {D : UFrame A} {U : UFrame I} {V : UFrame J}
    {I' : A → Type} {U' : ∀ a, UFrame (I' a)} {J' : A → Type} {V' : ∀ a, UFrame (J' a)}
    {W : I → WireSys B.N} {Y : J → WireSys B.N}
    {K : Career s U W} {L : Career s V Y} {b k x y wide}
    (π : (D.bind U').Reindex U) (ρ : (D.bind V').Reindex V)
    (wider : Qty → (A → Qty) → Prop)
    (wide' : A → Qty → Prop)
    {x' : ∀ a, (K.row π a).Draft} {y' : ∀ a, (L.row ρ a).Draft} :
    Clip K L b k wide x y → K.Audible wide x →
    (∀ q qs, wider q qs → Progress D K.f q qs →
      wide q ∧ ∀ᶠ a in D.f, wide' a (qs a)) →
    (∀ᶠ a in D.f, ∃ b' k',
      Clip (K.row π a) (L.row ρ a) b' k' (wide' a) (x' a) (y' a) ∧
      Ricochet b k (slice π a) (slice ρ a) b' k') →
    L.Resampled ρ wider y y' → K.Resampled π wider x x'
  actual
    {I A : Type} {D : UFrame A} {U : UFrame I}
    {I' : A → Type} {U' : ∀ a, UFrame (I' a)}
    {o : Outpost B} {l : S.Scope o.p} {e : S.QuakeShape}
    {K : Career s U (fun _ => o.sys)}
    {T : I → Terrain l (fun _ => e)} {b : Banner l e}
    {w} {f : K.Film w} {wide μ x}
    (π : (D.bind U').Reindex U)
    (wider : Qty → (A → Qty) → Prop)
    (wide' : A → Qty → Prop) (μ' : A → Qty → ℝ)
    {x' : ∀ a, (K.row π a).Draft} :
    K.Engages T b f wide μ x →
    (∀ q qs, wider q qs → Progress D K.f q qs →
      Tendsto (fun a => μ' a (qs a)) D.f (𝓝 (μ q)) ∧
      wide q ∧ ∀ᶠ a in D.f, wide' a (qs a)) →
    (∀ᶠ a in D.f,
      (K.row π a).Shows (fun i => T (slice π a i)) b
        (f.row π a) (wide' a) (μ' a) (x' a)) →
    K.Resampled π wider x x'

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
