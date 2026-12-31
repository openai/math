module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Terminal
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Mileage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SampleMileage
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Pocket

/-!
# Drawing from wages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : TFun N K}
  [Serre.Available.{0}]

variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {R : Theme I} {x : Years K R} {e : x.Buttons}
  {b : U.Branch (stage V)} {r : Shift x b (q.finalYears W)} {i : R.Pad U}
  {a : ℝ}

open Travel Lab _root_.CategoryTheory Filter
variable [U.CI] [BareLaw] [Theme.GrowLaw] [CableKit]
  [DriveLaw N] [CurtainLaw N] [SampleMileage N]
  [BookLaw]
  {m : Seal.Mode} {τ : q.Tariff (bareDepot K m)}

/-- Claim belongs to ribbon if terminal wages do. -/
theorem Shot.ribbon (shot : q.Shot e d s c F T W r i a)
    (h : x.Hum k) (good : ∀ j, (q.year (W j)).Hum k)
    (cash : τ.Pocket V c F T W)
    (draw : ∀ᶠ j in V.f, τ.Ribbons k c F (T j) (W j)) :
    τ.collect c F T W r i ∈ (h.pad m c i).ribbon := by
  let D := bareDepot K m
  have := shot.choir.ci
  have : frame.CI := by unfold frame UFrame.bindConst; infer_instance
  have : (stage V).CI := by unfold stage UFrame.bindConst; infer_instance
  let z : (q.finalYears W).Hum k := fun j => good _
  have scanned := SampleMileage.scan z m (.of_forall fun _ => inferInstance)
    shot.choir cash (draw.mono fun j y => y (good j))
  have paid : IsCharge (C := (q.collection D V c F T W).book.C.triCat)
      (Venue.pool V _ (τ.fees c F T W)) :=
    (Venue.Purse.cash cash).take_isCharge (shot.choir.stock (bareLaw K m)).inPrint
  obtain ⟨_,_,_,_,t,u,v,g',_⟩ := shot.delivers
  unfold Tariff.collect dues Venue.bill direct Depot.sendOff
  erw [paid.pull_comp]
  exact (t.cruise h z m u v g').ride.pull scanned

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
