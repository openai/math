module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Signal.Hoists.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Locker

/-!
# Through turning pay rate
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

structure Hoist (V : UFrame J)
    {book' : N.ChartBook c} (L : q.Locker D c W book) (L' : q.Locker D c W book')
    (T : J → Terrain l y) (T' : J → Terrain l y')
    (rel : O.Call → N.Call → Prop) (fare : ℝ) : Prop where
  left : L.Ready V c T
  right : L'.Ready V c T'
  delivers : ∀ᶠ j in V.f, ∀ ⦃u m z n⦄, q.Top c c (T j) u m → q.Top c c (T' j) z n →
    u = z → Theme.Agree u m n → Theme.Records.Augment frame c m c n fare →
    Delivers rel LinearMap.id (L.box j u m) (L'.box j z n)
      (D.incl frame (q.years fun _ => W j) c m n) fare

variable [Theme.GrowLaw] [Price.InitialAPI] [BookLaw]

theorem Hoist.turn
    {book' : N.ChartBook c} {L : q.Locker D c W book} {L' : q.Locker D c W book'}
    {rel fare}
    (h : Hoist V L L' T T' rel fare)
    (law : D.Law)
    (p : q.Gybe D γ d s c T T' W k i fare)
    {a b : ℝ} (rate : b = fare * a) :
    Delivers rel LinearMap.id (L.draw T k i a) (L'.draw T' k i b) (𝟙 _) 1 := by
  intro _ x x' hx hx' leg leg' t ht
  let v := L.flag x (leg.hom.script t)
  let v' := L'.flag x' (leg'.hom.script t)
  have e : Signal.Hoists V v v' T T' fare fare := by
    refine ⟨h.left.reef hx (leg.eligible ht),h.right.reef hx' (leg'.eligible ht),?_⟩
    filter_upwards [h.delivers] with _ g
    intro _ _ _ _ t t' eq ag aug
    exact (DG.DMap.collect_eq_iff _ _ _ p.nz).mp (g t t' eq ag aug leg leg' ht)
  have q : DG.DMap.pull (𝟙 _) (v'.dues c T' k i) = v'.dues c T' k i :=
    (Solvent.dues_charge (e.right.float le_rfl p.ne le_rfl p.right law)).pull_id
  rw [DG.DMap.collect_one]
  change b⁻¹ • DG.DMap.pull (𝟙 _) (v'.dues c T' k i) = a⁻¹ • v.dues c T k i
  rw [q,e.turn law p.nz p,rate,mul_inv_rev,mul_smul,inv_smul_smul₀ p.nz]

end Locker
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
