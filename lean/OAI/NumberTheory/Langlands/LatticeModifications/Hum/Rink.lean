module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tickets

/-!
# Ice and coal rink ABI

The leading-terms hypothesis for density-corner arguments. One limb
for each term actually needed in a single dust rental test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Supply Vacuum Dust Kiln Strings

variable {I : Type} {g : I → Gear}

abbrev Player (g : I → Gear) := ∀ i, Book (g i).N Badge

abbrev wire (b : Player g) (A : Badges) : Wire g :=
  fun i => (b i).v A

abbrev sing (b : Player g) (X Y Z : Badges) :
    Pair (wire b X) (wire b Y) (wire b Z) :=
  fun i => (b i).mul X Y Z

variable (U : UFrame I) (ι : Type) [Fintype ι]

/-- Parameters of a single rental test. -/
structure Rink (P : Curve) (u h : I → ℝ) (δ : ℝ) where
  /-- Charged width of the slice moves no more than s. -/
  s : I → ℝ
  /-- Width of each slice. -/
  t : I → ℝ
  thin : ∀ᶠ i in U.f, 0 ≤ s i ∧ 0 < t i ∧ s i + t i ≤ δ * h i ∧ 0 < u i
  q : Crystal.Aperture ι
  /-- True width is k times nominal width. -/
  k : ℝ
  pos : 0 < k
  /-- Density on sectors. -/
  ρ : ℝ
  cost (w : ℝ) (hw : 0 < w) :
    P w = ρ * ((k * w) ^ (Fintype.card ι) / (Fintype.card ι).factorial)


namespace Rink

variable {U ι} {P : Curve} {u h : I → ℝ} {δ : ℝ}
  (r : Rink U ι P u h δ) (b : Player g)

/-- Slow parameter limb. -/
structure Guest (A : Badges) (w : ℝ) where
  d : Dancer ι U (wire b A)
  width : d.frame.mask.B = r.k * w

/-- Fast limb, must have meter matching other fast limbs. -/
structure Patron (A : Badges) (w : ℝ) extends r.Guest b A w where
  density : d.frame.mask.u = r.ρ
  meter : ∀ᶠ i in U.f, d.m i = r.t i * u i

/-- Ice dances. -/
def Cold (c : Cell Badge) (a : ℝ) (t : Tuning) (H : Cut (wire b c.A)) : Prop :=
  ∃ x : r.Patron b c.A a, x.d.Marked H (r.k * (a - t.debt c.G)) ∧
    ∀ j ∈ c.G, ∃ (y : r.Guest b j (t.width j)) (z : r.Patron b (c.A ∪ j) (a + t.width j)),
      z.d.Rolls r.s r.t ∧ Dancer.Tango r.q (sing b _ _ _) x.d y.d z.d


/-- Coal dances. -/
def Hot (c : Cell Badge) (y : Badges) (a : ℝ) (t : Tuning) : Prop :=
  let B := c.A ∪ y
  ∃ (x : r.Patron b B (a + t.width y)) (w : r.Guest b y (t.width y)),
    ∀ j ∈ c.G.erase y, ∃ (v : r.Guest b j (t.width j))
      (n : r.Patron b (c.A ∪ j) (a + t.width j)) (z : r.Patron b (B ∪ j) (a + t.width y + t.width j)),
      z.d.Rolls r.s r.t ∧
      Dancer.Tango r.q (sing b _ _ _) x.d v.d z.d ∧
      Dancer.Tango r.q (sing b _ _ _) n.d w.d z.d

end Rink

/-- Dependency: all meters and shelves qualify. -/
structure RinkAPI : Prop where
  ice {I ι : Type} [Fintype ι] [Nonempty ι]
    {U : UFrame I} {g : I → Gear} {b : Player g} {P : Curve}
    {u h : I → ℝ} {δ : ℝ} {r : Rink U ι P u h δ} {c : Cell Badge} {a : ℝ} {t : Tuning}
    {H : Cut (wire b c.A)} :
    (∀ᶠ i in U.f, (g i).On) → 0 < δ → t.Warm c.G → t.debt c.G < a →
    r.Cold b c a t H →
      ∀ᶠ i in U.f, Rime (g i).g (b i) P c a t (u i) (h i) δ (H i)

  coal {I ι : Type} [Fintype ι] [Nonempty ι]
    {U : UFrame I} {g : I → Gear} {b : Player g} {P : Curve}
    {u : I → ℝ} {δ : ℝ} {r : Rink U ι P u (fun i => (g i).g.W) δ}
    {c : Cell Badge} {y : Badges} {a : ℝ} {t : Tuning} :
    (∀ᶠ i in U.f, (g i).On) → 0 < δ → t.Warm c.G → t.debt c.G < a →
    y ∈ c.G → r.Hot b c y a t →
      ∀ᶠ i in U.f, Lava (g i).g (b i) P c y a t (u i) δ


end OAI.NumberTheory.Langlands.LatticeModifications.Hum
