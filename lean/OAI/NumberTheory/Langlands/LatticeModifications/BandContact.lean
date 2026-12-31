module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StationBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

/-!
# Contact prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup EN Filter

def Micro.rowScale (m : Micro) (fine : Bool) : ℝ :=
  (if fine then m.finerBlur else m.ordinaryBlur) / m.bandwidth

namespace Rates

variable {F : Type} [Field F] [NumberField F]

variable (S : FieldSetup F)

/-- Film slots match through duration d up to archimedean offsets. In the
convention here `x` is the customer, and g is the shift towards x from y. -/
def Contacts {p : Nat.Primes} {R : Reel S.clock} (g : R.Groups)
    (i : Option g.Color) (x y : R.Film S.chassis p) (d : ℝ)
    (r : R.Slot → ℝ) : Prop :=
  ∀ j : g.Part i, ∃ h ∈ S.chart.cube (r j),
    (x j).See (y j) (S.move (R.summand j.val.1) h) d

def ReadyFilm {p : Nat.Primes} {R : Reel S.clock} (g : R.Groups)
    (i : Option g.Color) (x : R.Film S.chassis p) (D : ℝ) : Prop :=
  ∀ j : g.Part i, (x j).Sane ∧ (x j).Bounded D

structure Band.Ringer {R : Reel S.clock} (b : Band S.chassis R)
    (m : Micro) (D c : ℝ) (r : R.Slot → ℝ) : Prop where
  energy {K : LabelKit} {A : RateAtlas K} {G : Geo K} {p : Nat.Primes}
      {Q : Choir A G p} (h : Q.Valid)
      {g : R.Groups} {i} {x : R.Film S.chassis p} (hx : ReadyFilm S g i x D) :
    (b.echo Q g x i).energy m = b.energy Q m g i
  short {K : LabelKit} {A : RateAtlas K} {G : Geo K} {p : Nat.Primes}
      {Q : Choir A G p} (h : Q.Valid)
      {g : R.Groups} {i} {x y : R.Film S.chassis p}
      (hx : ReadyFilm S g i x D) (hy : ReadyFilm S g i y D)
      {ε d : ℝ} (he : ε ∈ Set.Icc 0 1) (hd : 0 ≤ d)
      (hxy : Contacts S g i x y d (fun j => c * ε^16 * r j)) :
    workerClock m * dist ((b.echo Q g x i).point d) ((b.echo Q g y i).point d)^2 ≤
      d^2 * ((ε + 10*b.zoom.soot)^2 * g.mass m i)

structure Ringing (t : Tuner) (c : ℝ) : Prop where
  pos : 0 < c
  raw :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {w : Stock m} {R : Reel S.clock} (k : Hire w R),
        (k.raw t S.chassis).Ringer S m m.coarse c (fun j => m.rowScale (k.finer j))
  heated :
    ∀ᶠ s in atTop, ∀ {K : LabelKit} {A : RateAtlas K} (f : Setup A t S.chassis s),
      (∀ j, f.level j ≤ s^(0.25:ℝ)) →
        f.band.Ringer S f.m (body s) c (fun j => Ink.resolution s (f.level j))

def BandContact (t : Tuner) : Prop := ∃ c, Ringing S t c

variable {S}

lemma Band.Ringer.rings {R : Reel S.clock} {b : Band S.chassis R}
    {m : Micro} {D c r} (h : b.Ringer S m D c r)
    {K : LabelKit} {A : RateAtlas K} {G : Geo K} {p : Nat.Primes}
    {Q : Choir A G p} (hq : Q.Valid)
    {g : R.Groups} {i} {x y : R.Film S.chassis p}
    (hx : ReadyFilm S g i x D) (hy : ReadyFilm S g i y D)
    {ε d f B u w l : ℝ} (he : ε ∈ Set.Icc 0 1) (hd : 0 < d) (hB : d ≤ B^3 * u)
    (hxy : Contacts S g i x y d (fun j => c * ε^16 * r j))
    (hf : 0 < f) (hf' : f < 1)
    (hl : l ≤ d * f * (w - (ε + 10*b.zoom.soot)^2 * g.mass m i / (2*(1-f)))) :
    Rings m B u (b.echo Q g x i) (b.echo Q g y i) w l := by
  refine ⟨d, f, hd, hB, hf, hf', hl.trans ?_⟩
  unfold RingFee
  gcongr
  rw [div_le_iff₀ (by positivity), mul_comm _ (d^2)]
  exact h.short hq hx hy he hd.le hxy

end Rates

end OAI.NumberTheory.Langlands.LatticeModifications
