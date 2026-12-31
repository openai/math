module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Smog

/-!
# Pricing and coverage guarantees

Statement shapes for stock pricing via coarse activation.
Each at a given scalar local evaluation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup
open scoped Ac

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {t : Tuner} {s : ℝ}
  (f : Setup A t h s)
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  (D : Vox A p C)

/-- Data of the mask at this evaluation.
(Compatibility, via window kernels, to be specified separately.) -/
structure Shutter where
  bankKer (i : f.g.Color) : D.cuts (f.bank (some i))
  out : FB C
  mask : Mor (D.wire f.lab) out

abbrev Testable (x : f.w.Songs h p) :=
  f.hire.Testable D (body s) x

namespace Shutter

variable {f D} (q : f.Shutter D)

/-- Through the width H, masked. -/
def ticket (H : ℝ) (x : f.w.Songs h p) : Sb (win H q.out) :=
  ((win H).map q.mask).push (f.w.ticket D H x)

/-- Coverage/classification of a film by detectors known covered.
Deduct u/B as tolerance (B = cap s). -/
def HidesFilm (u H : ℝ) (T : f.R.Film h p) (l : ℝ) : Prop :=
  l ≤ 0 ∨ ∃ a : f.g.Color → ℝ,
    l + u / cap s ≤ (∑ i, a i) ∧
    ∀ i, Hides D f.m (cap s) u H (f.energy D.choir (some i)) (q.bankKer i)
      (f.echo D.choir T (some i)) (a i)

/-- Coverage guarantee. -/
def Coverage : Prop :=
  ∀ {u H}, Counter (cap s) u H →
  ∀ {x : f.w.Songs h p}, f.Testable D x →
  ∀ {l}, q.HidesFilm u H (f.hire.film x) l →
    gap (q.ticket H x) (spend l ⊤) ≤ f.w.toll u

abbrev Small (H : ℝ) (i : f.g.Color) (n : Net D.geo (f.bank (some i))) :=
  Haze D f.m (cap s) H (f.energy D.choir (some i)) (q.bankKer i) n

/-- The High test is protected against the kernel via this detector net. -/
def Protected (u H : ℝ) (P : f.R.Plan f.g) (F : f.R.Swatches h)
    (i : f.g.Color) : Prop :=
  ∃ n : Net D.geo (f.bank (some i)),
    n.Fits f.m (f.energy D.choir (some i)) ∧ q.Small H i n ∧
    ∀ j, f.Repels D.choir u H P F i (n.ray j) (n.loss j)

variable [SemTensor C]

/-- Pays using radial and sparse pricing (masked). -/
def LowPrice : Prop :=
  ∀ {u H}, Counter (cap s) u H →
  ∀ {b : f.band.Tests D.choir f.g},
  f.band.TestsFit D.choir f.m (cap s) u b →
  (∀ i, q.Small H i (b (some i)).net) →
  ∀ {ι : Type} [Fintype ι] {x : ι → f.w.Songs h p} {lo hi : ι → ℝ},
  (∀ i, f.Testable D (x i)) →
  (∀ i, f.band.Fees D.choir f.m (cap s) u H b (f.hire.film (x i)) (lo i) (hi i)) →
  Pays H (fun i => q.ticket H (x i)) f.w.target lo hi (f.w.toll u)

/-- Pays using mixed pricing (masked). -/
def HighPrice : Prop :=
  ∀ {u H}, Counter (cap s) u H →
  ∀ {P : f.R.Plan f.g}, P.Fits f.level s u →
  ∀ {F : f.R.Swatches h},
  (∀ i, q.Protected u H P F i) →
  ∀ {ι : Type} [Fintype ι] {x : ι → f.w.Songs h p} {lo hi : ι → ℝ},
  (∀ i, f.Testable D (x i)) →
  (∀ i, f.Rehearses D.choir u H P F (f.hire.film (x i)) (lo i) (hi i)) →
  Pays H (fun i => q.ticket H (x i)) f.w.target lo hi (f.w.toll u)

structure Works : Prop where
  coverage : q.Coverage
  low : q.LowPrice
  high : q.HighPrice

end Shutter

/-- Pays using mixed pricing on an **unmasked** stock.
May use arbitrary large window. -/
def MixedPrice [SemTensor C] : Prop :=
  ∀ {u H}, 0 < u → u / cap s ≤ H →
  ∀ {P : f.R.Plan f.g}, P.Fits f.level s u →
  ∀ {F : f.R.Swatches h},
  ∀ {ι : Type} [Fintype ι] {x : ι → f.w.Songs h p} {lo hi : ι → ℝ},
  (∀ i, f.Testable D (x i)) →
  (∀ i, f.Rehearses D.choir u H P F (f.hire.film (x i)) (lo i) (hi i)) →
  Pays H (fun i => f.w.ticket D H (x i)) f.w.target lo hi (f.w.toll (u + H))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup
