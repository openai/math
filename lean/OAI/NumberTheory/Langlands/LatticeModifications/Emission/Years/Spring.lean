module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkedValue
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Translocation

/-! # Summer proof from provisions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open DG PIT Supply
open _root_.CategoryTheory Filter

noncomputable section

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
  {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}

lemma watts_coherent (h : x.Sweet U F m) : h.watts.Coherent := by
  intro i
  apply (h.watts i).coherent
  intro Z
  obtain ⟨X, f, hf⟩ := (h.balance i).roof Z
  exact ⟨X, ⟨Sq.epi f hf⟩⟩

variable [DayLaw] [CastLaw] [Bare.Hand]

section
variable [Serre.Available.{0}]

local notation "B" => x.tome U F m

lemma tome_bound {p s d} (a : x.Age U p s d F m) : (B).Bound := by
  intro v p hv
  have r : (B).bill.Stocked _ := a.prod.toStocked
  obtain ⟨c, hc⟩ := a.clearView.capped _ ((r.lit hv).toValue (show (0 : ℚ) ≤ 0 from le_rfl) r.basic.heading)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i t
  change len _ ((x i).lamp.eye.eval ((x.machine m).value ((B).box v p) i)) ≤ c at t
  rw [Bench.Eye.len_eval, (a.lamp i).scale, one_mul] at t
  exact t

end

lemma summer [Db.Law] [BUP.Law] [CanvasLaw] [WindLaw] [ScreenLaw] [RideLaw] :
    SummerLaw where
  db := inferInstance
  bup := inferInstance
  cast := inferInstance
  canvas := inferInstance
  wind := inferInstance
  screen := inferInstance
  ride := inferInstance
  sweet h := by
    have k := watts_coherent h
    obtain ⟨_, _, _, a⟩ := h
    obtain ⟨t, ht⟩ := a.decks.nonempty
    exact ⟨(a.decks.valid.tempo t ht).ci, k, tome_bound a, _, a.prod⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
