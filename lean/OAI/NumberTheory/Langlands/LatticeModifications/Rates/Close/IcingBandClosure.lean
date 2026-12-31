module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.IcingBand
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceGeometry
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceWeather
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Closure on rigorous fleets: IcingBand. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close

attribute [local instance]
  negativeAPI agencyAPI Campus.Close.feedbackKit haveLocale haveTrajectory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {A : RateAtlas K} {f : Fleet A p}

open FieldSetup Scope Quake Ice MGL EN Real _root_.Filter _root_.Topology

public theorem icingBand (rig : f.Rigorous) (l : S.Scope p) :
    IcingBand (fun D => f.has D) l := by
  intro n B
  obtain ⟨U,h1,hU,w⟩ := weather f rig (FeedbackKit.feedback f rig) rig.priceLaw
    ((NegativeAPI.getGuard S f.tuner).snow l) n B
  obtain ⟨hood,hood1,G⟩ := local_scene h1 hU
  refine ⟨hood,hood1,?_⟩
  intro a s T hT ht k N g hg
  obtain ⟨big,hbig,b,hb,wk⟩ := w a s T hT ht k
  obtain ⟨L,gk⟩ := G big hbig b hb
  obtain ⟨j,hj,rule⟩ := wk L
  refine ⟨j * g / ((N+1 : ℕ) : ℝ), by positivity, ?_⟩
  intro x c hc r V hV
  rw [div_mul_eq_mul_div] at hc
  filter_upwards [gk n r V hV,
    rule x g hg (N+1) (Nat.succ_pos _) c hc.1 ((lt_div_iff₀ (by positivity)).mp hc.2).le
      _ (S.levels.isCompact r)] with m grounds cold
  intro q e hk t ht norm u hu v τ _ P hN shelter cling apart M many _ _ _ _ _ _ _ _ D h _ _ card
  exact cold e hk t ht norm u hu v P M (Nat.le_succ_of_le hN)
    (fun i => (shelter i).tier) cling (grounds P shelter apart M many) D h card

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close
