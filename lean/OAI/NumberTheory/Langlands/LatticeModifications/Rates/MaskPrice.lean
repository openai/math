module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RawPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.HeatedPrice

/-!
# Pricing guarantees on a press

* At low level (`Band.License`): coverage and pricing via radial and sparse tests.
* High (`Setup.License`): additionally pricing via mixed tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open scoped Ac

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {t : Tuner} {s : ℝ} {m : Micro}
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {D : Vox A p C}
variable {R : Reel c} {w : Stock m}

/- License: the setup of routine low pricing at any band. -/
namespace Band

variable (b : Band h R)

abbrev Layout (A : RateAtlas K) (g : R.Groups) (w : Stock m) :=
  Press (w.lab A h) (b.bank A g)

variable {g : R.Groups} {M : b.Layout A g w}
  (B : ℝ) (k : M.Cuts D)

/-- Earn coverage via each bank, detectors hidden by the mask.
In particular, no prescription on kernel containment or survival. -/
def HidesFilm (u H : ℝ) (T : R.Film h p) (l : ℝ) : Prop :=
  l ≤ 0 ∨ ∃ a : g.Color → ℝ,
    l + u / B ≤ (∑ i, a i) ∧
    ∀ i, Hides D m B u H (b.energy D.choir m g (some i)) (k i)
      (b.echo D.choir g T (some i)) (a i)

abbrev Small (H : ℝ) (i : g.Color) (n : Net D.geo (b.bank A g (some i))) :=
  Haze D m B H (b.energy D.choir m g (some i)) (k i) n

variable [SemTensor C]

/-- Guarantees for the press using a given band and preparation morphism.
The kernel cuts k may be arbitrary. `B` cap, `L` detection body threshold. -/
structure License (B L : ℝ) (r : Hire w R) (f : M.Prep D) : Prop where
  coverage (k : M.Cuts D) {u H} : Counter B u H →
    ∀ {x : w.Songs h p}, r.Testable D L x →
    ∀ {l}, b.HidesFilm B k u H (r.film x) l →
      gap (((win H).map (M.mask f k)).push (w.ticket D H x)) (spend l ⊤) ≤ w.toll u
  low (k : M.Cuts D) {u H} : Counter B u H →
    ∀ {a : b.Tests D.choir g},
    b.TestsFit D.choir m B u a →
    (∀ i, b.Small B k H i (a (some i)).net) →
    ∀ {ι : Type} [Fintype ι] {x : ι → w.Songs h p} {lo hi : ι → ℝ},
    (∀ i, r.Testable D L (x i)) →
    (∀ i, b.Fees D.choir m B u H a (r.film (x i)) (lo i) (hi i)) →
    Pays H (fun i => ((win H).map (M.mask f k)).push (w.ticket D H (x i)))
      w.target lo hi (w.toll u)

end Band

/-- Raw press layout. -/
abbrev Hire.Layout (r : Hire w R) (A : RateAtlas K) (t : Tuner) (h : Chassis c) (g : R.Groups) :=
  (r.raw t h).Layout A g w

abbrev Hire.License [SemTensor C] (r : Hire w R) {g : R.Groups}
    {M : r.Layout A t h g} (f : M.Prep D) :=
  (r.raw t h).License (rawCap m) m.coarse r f

namespace Setup

variable (q : Setup A t h s)

/-- Heated press layout. -/
abbrev Layout := q.band.Layout A q.g q.w

variable {M : q.Layout}

def shutter (f : M.Prep D) (k : M.Cuts D) : q.Shutter D where
  bankKer := k
  out := M.target k
  mask := M.mask f k

variable [SemTensor C]

/-- Pricing guarantees at a heated setup. -/
def License (f : M.Prep D) : Prop :=
  ∀ k : M.Cuts D, (q.shutter f k).Works

theorem license_iff {f : M.Prep D} : q.License f ↔
    q.band.License (cap s) (body s) q.hire f ∧
    ∀ k, (q.shutter f k).HighPrice := by
  constructor
  · intro hl
    exact ⟨⟨fun k => (hl k).coverage, fun k => (hl k).low⟩, fun k => (hl k).high⟩
  · rintro ⟨l,v⟩ k
    exact ⟨l.coverage k, l.low k, v k⟩

end Setup
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
