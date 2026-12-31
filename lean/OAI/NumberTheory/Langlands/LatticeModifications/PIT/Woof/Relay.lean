module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Candle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary

/-!
# Row certificates

A candle transfers from row certificates whenever fees relay from the row
stations to the main one. For literal retakes (row plate pairs read from
main plate pairs), relay follows from the peer criterion at the main station.
Indeed we test paying over fixed-width contexts. Their rereads are
legitimate row contexts.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof

open Supply Filter

variable {I J D ι : Type} {U : UFrame I} {B : I → Type}
variable {M : Machine J} {p : Lamps M} {n : ℕ}
variable (w : Woof J U B) {s : Station J}

@[instance_reducible]
def switch (p : Switchboard M) (i) : Switchboard (w.machine M i) where
  mode b := p.mode (w.toYear i b)
  select b := p.select (w.toYear i b)

@[instance_reducible]
def forge (p : Forge M) (i) : Forge (w.machine M i) where
  n := p.n
  x := p.x
  mark := p.mark
  net := w.switch p.net i
  allow b := p.allow (w.toYear i b)

@[instance_reducible]
def guard (g : Guard M) (i) : Guard (w.machine M i) where
  accepts b := g.accepts (w.toYear i b)

variable {w}

/-- Choose year precision meeting all slow row requirements. -/
lemma Collects.slow (c : w.Collects) {Q : ∀ i, (B i → ℕ) → Prop}
    (h : ∀ᶠ i in U.f, Forge.Slow (w.inner i) (Q i)) :
    ∃ y, ∀ᶠ i in U.f,
      Tendsto (w.read y i) (w.inner i).f atTop ∧ Q i (w.read y i) := by
  obtain ⟨m, hm⟩ := U.eventually_exists.mp h
  obtain ⟨y, hy⟩ := c m
  use y
  filter_upwards [hm,hy] with i hi e
  have t := hi.1.congr' e.symm
  exact ⟨t,hi.2 _ t e.le⟩

variable {a : Forge M} {g : Guard M} {R : J → Tokens} {k : J → ℕ}

lemma Holds.stock (hw : w.Holds s.U) :
    a.Stock s g R k ↔
      ∀ᶠ i in U.f,
        (w.forge a i).Stock (w.station s i) (w.guard g i) (w.read R i) (w.read k i) :=
  hw.iff

variable {E : Battery M} {Y : Fin n → J → Tokens}

lemma Holds.presses (hw : w.Holds s.U) {t} {f : ∀ b, StepOp (Y b) E} :
    a.Presses s R k t f ↔
      ∀ᶠ i in U.f,
        (w.forge a i).Presses (w.station s i) (w.read R i) (w.read k i) t (w.steps f i) :=
  hw.iff

lemma Holds.fixed (hw : w.Holds s.U) (hpad : 0 ≤ s.pad)
    {x A m} (mark : OrdMark s x A m) (fixed : s.Fixed x A) :
    ∀ᶠ i in U.f, OrdMark (w.station s i) x (w.read A i) (w.read m i) ∧
      (w.station s i).Fixed x (w.read A i) := by
  filter_upwards [hw.isOpen fixed.1, hw.iff.mp fixed.2, hw.allowed mark.allowed,
    hw.iff.mp mark.marked, hw.iff.mp mark.gate, hw.iff.mp mark.plain]
    with i o e u m g pl
  exact ⟨⟨⟨mark.white, Near.precise (s := w.station s i) hpad mark.width.supports e,
    u,m,g,o.spare⟩,pl⟩,o,e⟩

variable [AddCommGroup D] {θ : ℚ →+ Entry J D}
variable {d : Duplex p D} {h : Heading D ι}
variable {rowD : ∀ i, Duplex (w.lamp p i) D} {rowH : I → Heading D ι}

/-- Row candle certificates suffice if fees relay. -/
lemma Relays.candle
    (relay : w.Relays s θ d h rowD rowH) (hw : w.Holds s.U)
    (fixed : ∀ t : ℚ, 0 < t → ∀ᶠ j in s.U.f, (θ t).year j = (θ t).width)
    (row : ∀ᶠ i in U.f,
      (w.forge a i).Candle (w.station s i) (rowD i) (rowH i)
        (w.ray θ i) (w.read R i) (w.read k i)) :
    a.Candle s d h θ R k := by
  intro t ht Y E f setup presses
  have pass := ((hw.setup (fixed t ht) setup).and ((hw.presses.mp presses).and row)).mono
    (fun i hi => And.intro hi.1 (hi.2.2 t ht (w.steps f i) hi.1 hi.2.1))
  have q : Quiet s Y := hw.quiet.mpr (pass.mono fun _ hi => hi.2.1)
  exact ⟨q, relay t ht f setup q pass⟩

lemma Holds.footlights
    (hw : w.Holds s.U) (hpad : 0 ≤ s.pad)
    {width yaw} {f : ∀ b, StepOp (Y b) E}
    (row : ∀ᶠ i in U.f, Footlights (w.station s i) (w.station s i).Fixed
      (w.duplex d i) h width yaw (w.steps f i)) :
    Footlights s s.Fixed d h width yaw f := by
  obtain ⟨_,i₀⟩ := row.exists
  refine ⟨hw.quiet.mpr (row.mono fun _ hi => hi.plain), i₀.raises, ?_, ?_⟩
  · intro x b hb j c A m mark fixed fits
    apply hw.tendsto
    filter_upwards [row, hw.fixed hpad mark fixed, hw.fits fits] with i hi m f
    exact hi.pay hb j c _ _ m.1 m.2 f
  · intro x b live A m mark fixed fits k
    apply hw.tendsto
    filter_upwards [row, hw.fixed hpad mark fixed, hw.fits fits] with i hi m f
    exact hi.cube x b live _ _ m.1 m.2 f k

/-- Fees relay when plate pairs are literal retakes. -/
lemma Holds.relays
    (hw : w.Holds s.U) (hs : s.Adjusted) (rates : d.Rates s h) (peer : d.Peer s h) :
    w.Relays s θ d h (w.duplex d) (fun _ => h) := by
  intro t _ n Y E f setup _ row
  apply And.right
  apply (peer.fixed_iff hs rates setup).mp
  exact hw.footlights hs.pad (row.mono fun _ hi => hi.2.2.fixed hi.2.1)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof
