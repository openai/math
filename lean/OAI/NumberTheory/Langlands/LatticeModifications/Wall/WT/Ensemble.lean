module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activated

/-!
# Measuring from possibly stricter supports

Here `Measures` for a fixed finite decorated tuple of inputs.
For a WK representative of the sum of year legends (in a given degree),
possibly on another node with smaller support,
get an actual recipe carrying certification relative to it,
and still billing the whole sum. Any recipe for the sum bills it.
Thus one has a choice of paying on smaller support, on standard support,
or via splitting into auxiliary monomial summands.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Mint Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {d : Dial S σ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
variable [ReelBase R]
  {a : ℕ} {i : R.I} {j l : ℕ} {ι : Type}

namespace WT.Ensemble

open Filter Lamp Lab Setting

structure Paid {q : Years S a A.floor} {c : (daily A d i q).cells}
    {α} (r : (daily A d i q).Recipe j α c)
    (m : A.D.plaques.simple → (A.alcove d).Prices) : Prop where
  valid : r.offer.Valid (A.alcove d)
  fine : AfterFine A.D r.offer.CanTest
  agrees (w) : m w = r.offer.fare (A.alcove d) w
  menus (w) : ∃ (P : A.D.Batch) (f : P.I → ℂ),
    P.step f = w ∧ r.offer.Menu P r.offer.sectors 0
  cooks {P K v} : r.offer.Menu P K v →
    ∀ᶠ Z : A.Rig in atTop, ∀ z : (A.alcove d).shelf.Active Z,
      Nonempty (r.offer.House P K v (A.alcove d) z)
  reads {P K v} (n : r.offer.Menu P K v) (f) {k : (A.alcove d).Spot → ℂ}
      (rep : m (P.step f) = k) :
    ∀ᶠ Z : A.Rig in atTop, ∀ {z : (A.alcove d).shelf.Active Z}
      (h : r.offer.House P K v (A.alcove d) z) (M : Meter ((A.alcove d).q Z)),
        k ⟨Z,z,M⟩ = Offer.plate h f M.eval
  rate : ∃ (t : RateTag) (w K : ℝ),
    t.j = j ∧ 0 < w ∧ 0 ≤ K ∧ r.offer.Rate (A.alcove d) t w K
  activated {P K v Z} {z : (A.alcove d).shelf.Active Z}
      (h : r.offer.House P K v (A.alcove d) z) (k) : r.Activated h k
  lower {V W} (t : r.offer.CanTest V W) (δ) {y} (le : y ≤ q) :
    let dye := Dye.one δ (Plaques.flood (R.keystone y.1.t) W)
    dye.Ok (R.keystone y.1.t) (R.border a) ∧
    y.2.1.Shines i dye (y.2.1.light i dye) ∧
    (y.2.1.down q.2.1 le i Unit).Reads (r.scan δ W) (y.2.1.light i dye)

def actual (high : A.floor ≤ l) (q : Years S a l) : Years S a A.floor :=
  ⟨q.1, q.2.1, high.trans q.2.2⟩

abbrev reelAt (S : Shape R) (i : R.I) (a l : ℕ) := S.reel i a l Unit

variable [ReelLegend R]
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  (A d j) (e : ι → (S.profile i).Aux → ℕ)
  (x : ι → Input S i a) (B : Finset ι)

def combined (q : Years S a l) :=
  ∑ b ∈ B, q.2.1.legend i (e b) (x b)

def amount (w) :=
  ∑ b ∈ B, measure A d i j (e b) (MarkCH.inject A.D.stepRep (x b) w)

structure Measures : Prop where
  later : ∃ l, A.floor ≤ l ∧ S.Bright l
  available : ∃ q c, Nonempty ((daily A d i q).Recipe j (combined e x B q) c)
  paid {q c} (r : (daily A d i q).Recipe j (combined e x B q) c) :
    Paid r (amount A d j e x B)
  warrant {l : ℕ} (high : A.floor ≤ l) (bright : S.Bright l)
      (q : Years S a l)
      {X : Node R.k} (u : (q.2.1.node i Unit).Map X) (y : X.K)
      (eq : EO.part j (u.pull (EO.charge y)) = EO.part j (combined e x B q)) :
    ∃ q', ∃ n : q ≤ q', ∃ c,
    ∃ r : (daily A d i (actual high q')).Recipe j (combined e x B (actual high q')) c,
      (r.frame.backedBy (((reelAt S i a l).step n).trans u)).Matches r.script j y

end WT.Ensemble
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
