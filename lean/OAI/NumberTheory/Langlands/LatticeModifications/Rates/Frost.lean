module

public import OAI.NumberTheory.Langlands.LatticeModifications.BandContact
public import OAI.NumberTheory.Langlands.LatticeModifications.IcingPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Tray

/-!
# Far detectors

Worker slots over bounded recuts. The number of layers and price constants need not
depend on the compact truncation of labels if the detector foot is readable with a
fixed compact open subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Scope.Quake Filter EN MGL _root_.Topology

/-- Net with a constant loss. -/
def Band.sprig {Leg : Type} {c : ClockData Leg} {h : Chassis c} {R : Reel c}
    {p : Nat.Primes} {K : LabelKit} {G : Geo K} {A : RateAtlas K}
    (b : Band h R) (Q : Choir A G p) (g : R.Groups) (i : Option g.Color)
    {I : Type} [Fintype I] (F : I → R.Film h p) (loss : ℝ) :
    Net G (b.bank A g i) where
  Idx := I
  ray z := b.echo Q g (F z) i
  loss _ := loss

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

variable {m : Micro} {w : Stock m} {R : Reel S.clock}

def FrostMatch {q : l.Quake} {s} (k : Hire w R) (g : R.Groups) (i : Option g.Color)
    (n : ℕ) (t : S.clock.Color) (X : q.Site s) (f : R.Film S.chassis p) : Prop :=
  X.string.Bounded n ∧
  ∀ j : g.Part i, f j = X.path (S.dial t (k.variant j))
    (R.summand j.val.1) (k.recut j).val

def FrostApart {q : l.Quake} {s} (m : Micro) (X Y : q.Site s) : Prop :=
  ∀ a : l.Window, a.1 ∈ S.chart.cube m.coldSide →
    (X.window a).Common Y → ¬ SameReduction (X.window a).string Y.string

def FrostRings (k : Hire w R) (g : R.Groups) (i : Option g.Color)
    (t : Tuner) (r loss : ℝ) : Prop :=
  ∀ {p : Nat.Primes} {K : LabelKit} {G : Geo K} {A : RateAtlas K}
    {Q : Choir A G p}, Q.Valid →
    ∀ {x y : R.Film S.chassis p}, ReadyFilm S g i x m.coarse → ReadyFilm S g i y m.coarse →
      ∀ {d B u}, 0 < d → d ≤ B^3 * u → Contacts S g i x y d (fun _ ↦ r) →
        ∀ {v h}, loss / 2 ≤ v → h ≤ d * loss / 8 →
          let b := k.raw t S.chassis
          Rings m B u (b.echo Q g x i) (b.echo Q g y i) v h

def FrostSparse (a : S.QuakeShape) (s : Bool) (U : Set S.clock.Color) (n : ℕ)
    (D : Set (AutoSpace S.n F)) (P : l.geometry.Foot)
    (k : Hire w R) (g : R.Groups) (i : Option g.Color)
    (t : Tuner) (loss : ℝ) (layer : Finset (Offset S.n F))
    (d : Offset S.n F) : Prop :=
  ∀ {K : LabelKit} {G : Geo K} {A : RateAtlas K} {Q : Choir A G p}, Q.Valid →
    ∀ {q : l.Quake}, q.shape = a → ∀ c ∈ U,
    ∀ {I : Type} [Fintype I] (φ : I ↪ layer)
      {x : I → q.Site s},
      (∀ j, (x j).label = l.geometry.shift P.base (d * (φ j : Offset S.n F))) →
    ∀ {f : I → R.Film S.chassis p}, (∀ j, FrostMatch k g i n c (x j) (f j)) →
      ∀ {δ}, δ ≤ loss →
        let b := k.raw t S.chassis
        let E := b.energy Q m g i
        let net := b.sprig Q g i f loss
        net.Sparse m E δ ∧
          (∀ {y : q.Site s} {z}, FrostMatch k g i n c y z → y.label ∈ D →
            (∀ j, FrostApart m (x j) y) →
            (net.add (b.echo Q g z i) 0).Sparse m E δ)

def FrostLaw (l : S.Scope p) (t : Tuner) : Prop :=
  ∀ (a : S.QuakeShape) (s : Bool) (U : Set S.clock.Color), IsCompact U →
    (∀ c ∈ U, Ordered p a s c) →
    ∀ (n k : ℕ) (J : Subgroup l.J), IsCompact (J : Set l.J) → IsOpen (J : Set l.J) →
    ∃ j > (0 : ℝ), ∃ b > (0 : ℝ), ∃ N > 0,
      ∀ (x : Chip) (D), IsCompact D → ∀ (P), l.Reads J P → ∃ V ∈ 𝓝 (1 : Offset S.n F),
      ∀ᶠ m in comap Micro.M atTop,
        ∀ (hk : k < m.trunc) (w : Stock m) (leaf : Bool → w.Leaf),
          (∀ v, w.worker (leaf v) = (⟨k, hk⟩, v)) →
          (∀ v, w.chip (leaf v) = x) →
          let loss := j * x.width
          let r := b * m.rowScale true
          ∃ T : Tray S.clock w,
            (∀ z, T.leaf z ∈ Set.range leaf ∧
              (T.row z).1 = none ∧ (T.row z).2.2.val ∈ Set.Icc 0 1) ∧
            Tray.Fits (fun _ : Fin N ↦ T) ∧
            (N:ℝ) * T.mass ≤ x.width ∧
            (∀ {R} (h : Hire w R) (g : R.Groups) (i), T.Layout h g i →
              FrostRings h g i t (4*r) loss) ∧
            ∀ M ⊆ closure (P.mask : Set (Offset S.n F)),
              ∃ Z : Fin N → Finset (Offset S.n F),
                (∀ x ∈ M, ∃ y, ∃ z ∈ Z y, z⁻¹ * x ∈ S.chart.cube r) ∧
                ∀ y, (Z y : Set (Offset S.n F)) ⊆ M ∧
                  ((Z y).card:ℝ) ≤ pot m.M 0.0001 ∧
                  ∀ {R} (h : Hire w R) (g : R.Groups) (i), T.Layout h g i →
                    ∀ d ∈ V, FrostSparse a s U n D P h g i t loss (Z y) d

/-! ## Detectors on heated messages -/

def cinderCount (S : FieldSetup F) (s : ℝ) : ℕ :=
  ⌊s ^ (60 * S.g)⌋₊

def cinderMesh (s : ℝ) (k : ℕ) : ℝ := s ^ (-50:ℝ) * Ink.resolution s k

def CinderMark (P : l.geometry.Foot) (n : ℕ) (B : ℝ)
    {I : Type} (φ : I → Offset S.n F) (f : I → R.Film S.chassis p)
    (j : R.Slot) : Prop :=
  R.summand j.1 = none ∧
  ∃ (q : l.Quake) (s : Bool) (t : S.clock.Color),
    Ordered p q.shape s t ∧ ‖t‖ ≤ B ∧
    ∃ v h, ∀ i, ∃ x : q.Site s,
      x.string.Bounded n ∧ x.label = l.geometry.shift P.base (φ i) ∧
      f i j = x.path (S.dial t v) (R.summand j.1) h

def CinderSparse (P : l.geometry.Foot) (n : ℕ) (B : ℝ)
    (t : Tuner) (s : ℝ) (k : ℕ) (layer : Finset (Offset S.n F))
    (d : Offset S.n F) : Prop :=
  ∀ {K : LabelKit} {G : Geo K} {A : RateAtlas K} {Q : Choir A G p}, Q.Valid →
    ∀ (y : Setup A t S.chassis s), (∀ j, y.level j ≤ s ^ (0.25:ℝ)) →
    ∀ (i : Option y.g.Color),
      let mass := y.g.mass y.m i
      0 < mass →
      ∀ {I : Type} [Fintype I] (φ : I ↪ layer) (f : I → y.R.Film S.chassis p),
      ∀ M : Finset (y.g.Part i),
        mass * s ^ (-0.05:ℝ) ≤ ∑ j ∈ M, y.R.wt y.m j.val.1 →
        (∀ j ∈ M, y.level j ≤ k ∧
          CinderMark P n B (fun h ↦ d * (φ h : Offset S.n F)) f j) →
        ∀ {loss δ}, max loss δ ≤ mass * s ^ (-1.9:ℝ) →
        (y.band.sprig Q y.g i f loss).Sparse y.m (y.band.energy Q y.m y.g i) δ

def CinderLaw (l : S.Scope p) (t : Tuner) : Prop :=
  ∀ n B (J : Subgroup l.J), IsCompact (J : Set l.J) → IsOpen (J : Set l.J) →
  ∀ P, l.Reads J P → ∃ V ∈ 𝓝 (1 : Offset S.n F),
  ∀ᶠ s in atTop, ∀ k, ∀ M ⊆ closure (P.mask : Set (Offset S.n F)),
    ∃ Z : Fin (cinderCount S s) → Finset (Offset S.n F),
      (∀ x ∈ M, ∃ y, ∃ z ∈ Z y, z⁻¹ * x ∈ S.chart.cube (cinderMesh s k)) ∧
      ∀ y, (Z y : Set (Offset S.n F)) ⊆ M ∧
        (∀ m, Budget m s → ((Z y).card:ℝ) ≤ pot m.M 0.0001) ∧
        ∀ d ∈ V, CinderSparse P n B t s k (Z y) d

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
