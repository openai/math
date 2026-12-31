module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Signal.Flags.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Locker
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stable.BountyFunds

/-!
# Normalized visibility waves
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


namespace Locker

variable {o : Seal.Mode}
  {book' : N.ChartBook F}

structure Reel (V : UFrame J)
    (L : q.Locker (bareDepot K o) c W book) (L' : q.Locker (bareDepot K o) F W book')
    (T : J → Terrain l y) (rel : O.Call → N.Call → Prop) : Prop where
  left : L.Ready V F T
  right : L'.Ready V F T
  offers : ∀ᶠ j in V.f, ∀ ⦃u m⦄, q.Top F F (T j) u m →
    let z := (q.years fun _ => W j).fringe frame o c F m
    Offers (P := z.scene) (m := o) rel (c.extendTo F) (L.box j u m) (L'.box j u m) z.cast

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [DayLaw] [SealLaw]

theorem Reel.raise
    {L : q.Locker (bareDepot K o) c W book} {L' : q.Locker (bareDepot K o) F W book'}
    {rel}
    (h : Reel V L L' T rel)
    (law : (bareDepot K o).Law) (tell : Tells K o)
    {j f} (p : q.Reach o γ d s c F T W k i j f)
    (a : ℝ) :
    Delivers rel (c.extendTo F) (L.draw T k i a) (L'.draw T k j a) f 1 := by
  intro w x x' hx hx' leg leg' t ht
  let v := L.flag x (leg.hom.script t)
  let v' := L'.flag x' (leg'.hom.script t)
  have e : Signal.Flags V v v' T := by
    refine ⟨h.left.reef hx (leg.eligible ht), h.right.reef hx' (leg'.eligible ht), ?_, ?_⟩
    · filter_upwards [h.offers] with _ g
      exact fun _ _ t => g t leg leg' ht
    · obtain ⟨B,st⟩ := h.right.stable
      obtain ⟨u,z,cheap⟩ := ht.reach w.healthy.valid (orth c).unit_pos
      refine ⟨B.bill u z,?_⟩
      filter_upwards [st] with _ g
      exact fun _ _ t => (g t).funds_quote leg' (orth c).unit_pos.nn cheap
  rw [DG.DMap.collect_one]
  change a⁻¹ • f.pull (v'.dues F T k j) = a⁻¹ • v.dues c T k i
  rw [e.raise law tell p]

end Locker
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
