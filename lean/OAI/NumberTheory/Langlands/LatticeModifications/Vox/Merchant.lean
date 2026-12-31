module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sale
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.CategoryTheory.Langlands.ReductionTail
public import OAI.NumberTheory.Langlands.RayDefs

/-!
# Selling leaves

Paper 4, §36. External ABI for scanner/worker pricing, single-leaf.
 `Merchant`: all (worker) sales clear.
 `Desk`: common (scanner) denominator, with reserve measured on any
 group of samples (see `Gains`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Vox

open CategoryTheory.Langlands
open EN Rates
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] (D : Vox R p C)
    {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {m : Micro} {l : m.Leaf} (x : Chip)

def songDir (s : h.Songs p m l) : Tits (State D.geo (h.leafLab R x m l)) :=
  titsEnd ((D.vibe s).voltage x).point

/-- (Worker) sale criterion on one song. -/
def Sold (u H : ℝ) (b : State D.geo (h.leafLab R x m l)) (a : ℝ)
    (s : h.Songs p m l) (lo hi : ℝ) : Prop :=
  ((D.vibe s).Taut x → OnSale m u H (D.songDir x s) 0 b a lo hi) ∧
  (¬ (D.vibe s).Taut x → H ≤ hi)

lemma sold_of_taut {u H : ℝ} {b : State D.geo (h.leafLab R x m l)} {a : ℝ}
    {s : h.Songs p m l} {lo hi : ℝ} (ht : (D.vibe s).Taut x)
    (hs : OnSale m u H (D.songDir x s) 0 b a lo hi) :
    D.Sold x u H b a s lo hi :=
  ⟨fun _ => hs, fun h => (h ht).elim⟩

/-- Probe pricing property. -/
def Merchant [SemTensor C] (m : Micro) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {l : m.Leaf} {x : Chip} {u H q : ℝ} {b : State D.geo (h.leafLab R x m l)},
  SaleOK m u H q 0 b →
  ∀ {a : ℝ} {ι : Type} [Fintype ι] {s : ι → h.Songs p m l} {lo hi : ι → ℝ},
  (∀ i, D.Sold x u H b a (s i) (lo i) (hi i)) →
    Pays H (fun i => genRed H (D.leaf x (s i) q))
      (m.leafTail q) lo hi (saleTol m u q)

/-- A common denominator for scanner pricing.
Even if cutoff below is higher than the window we still need the gap bound. -/
structure Desk (u H q : ℝ) (b : State D.geo (h.leafLab R x m l)) (a : ℝ) where
  base : Sb (win H (D.wire (h.leafLab R x m l)))
  low : ∀ (s : h.Songs p m l) (lo : ℝ),
    SaleLow m u H (D.songDir x s) 0 b a lo →
      gap (genTail H lo (D.leaf x s q)) base ≤ saleTol m u q

namespace Desk

variable {D x} {u H q : ℝ} {b : State D.geo (h.leafLab R x m l)} {a : ℝ}

/-- On this group of samples, one can gain mass r. -/
def Gains (d : D.Desk x u H q b a) {ι : Type} [Fintype ι]
    (s : ι → h.Songs p m l) (r : ℝ) : Prop :=
  ∀ {e}, (∀ i, SaleLive m u (D.songDir x (s i)) 0 b e a) →
  ∀ {z : ℝ}, 0 ≤ z → z ≤ H →
  ∀ {t : ι → ℝ}, (∀ i,
    beta (D.songDir x (s i)) 0 b - a + saleSlack m u + z ≤ min (t i) H) →
    z * r ≤
      gap (Finset.univ.sup (fun i => genTail H (t i) (D.leaf x (s i) q))) d.base +
        Fintype.card ι * saleTol m u q

end Desk

end OAI.NumberTheory.Langlands.LatticeModifications.Vox
