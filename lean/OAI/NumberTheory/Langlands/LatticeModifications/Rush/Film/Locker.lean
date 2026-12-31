module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reef
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry

/-!
# Annual book wages to normalized campaign bounties
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A A' : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r r' : Face → ℝ}
  {i : R.Pad U}

open Wall Ordnance ChartBook Bounty

variable {Ra Rb : Wall.Roster} {Sa : Wall.Shape Ra} {Sb : Wall.Shape Rb}
  {O : Ordnance Sa} {N : Ordnance Sb}
  {book : O.ChartBook c}


structure Locker (q : Film l K S) (D : Depot K) (c : Face) (W : J → ℝ)
    (book : O.ChartBook c) where
  box : ∀ j, Deck frame → ∀ m, book.Bounty (D.Venue frame (q.years fun _ => W j) c m)

namespace Locker

variable (L : q.Locker D c W book)

def flag (a : O.Rig) (s : book.shelf.Script a) : q.Signal D c W where
  hue j u m := (L.box j u m).wage a s

def draw (T : J → Terrain l y)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) (r : ℝ) :
    book.Bounty (D.hub x c i) where
  wage a s := r⁻¹ • (L.flag a s).dues c T k i

structure Ready (V : UFrame J) (F : Face) (T : J → Terrain l y) : Prop where
  stable : ∃ B : Tariff, ∀ᶠ j in V.f, ∀ ⦃u m⦄, q.Top c F (T j) u m →
    (L.box j u m).Stable B
  carries : ∀ᶠ j in V.f, ∀ ⦃u m z n⦄, q.Top c F (T j) u m → q.Top c F (T j) z n →
    u ⊆ z → Theme.Agree u m n → Theme.Records.Augment frame c m c n 1 →
    Carries (L.box j u m) (L.box j z n) (D.incl frame (q.years fun _ => W j) c m n) 1

variable {L}

lemma Ready.reef (h : L.Ready V F T) {a s}
    (ha : book.shelf.Active a) (hs : (book.q a).dir.Eligible s) :
    (L.flag a s).Reef V F T := by
  obtain ⟨B,st⟩ := h.stable
  obtain ⟨t,r,cheap⟩ := hs.reach (book.quote a ha).healthy.valid (orth c).unit_pos
  constructor
  · filter_upwards [st,h.carries] with j e w
    constructor
    · exact fun t => (e t).isCharge ha hs
    · intro u m z n t t' le ag aug
      rw [← DG.DMap.collect_one]
      exact w t t' le ag aug ha hs
  · exact ⟨B.bill t r, st.mono fun _ e _ _ t => (e t).funds ha (orth c).unit_pos.nn cheap⟩

end Locker
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
