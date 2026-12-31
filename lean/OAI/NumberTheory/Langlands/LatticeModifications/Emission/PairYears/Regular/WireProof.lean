module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WireLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular.Couple
import OAI.NumberTheory.Langlands.LatticeModifications.Cover

/-!
# Certifying via a common abacus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular

open Probe Lab
open PIT Supply _root_.Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}] {σ : Type} [Fintype σ] {d : σ → ℕ}

local notation "M" => P.yr.machine m
local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

lemma fromCommon [CanvasLaw] [CastLaw] [Test.RFLaw] [DayLaw]
    (h : P.Regular U r s) (c : P.Both U bt n F m)
    {a : Abacus M Idle (Line ℚ d)} {u : Stencil σ F} {x y}
    (v : a.Valid B u x (.id _)) (w : a.Valid W u y (.id _))
    (e : u.route.Enters (orthant σ) (W).test.cone)
    (b : u.Covers F.cone) (k : Seal.Mode) :
    (P.yr.plate U k F m).Widens (P.wide.plate U k F m) r ∧
    ∀ {i p q}, P.WireFits U F m s (x := i) p q →
      (P.yr.plate U k F m).Certifies (P.wide.plate U k F m) r p q := by
  obtain rfl := tendsto_nhds_unique v.scaled.tends w.scaled.tends
  obtain ⟨_, g⟩ := c.yr
  obtain ⟨_, l⟩ := c.wide
  have z := h.casing a c (w.high l.prod.toStocked e)
  have master := (W).reader.heart.master.toGood
  obtain ⟨_, gw⟩ := (g.lights k).staffed.bound
  obtain ⟨_, lw⟩ := (l.lights k).staffed.bound
  have wide := (l.polished.feeds k w).beam lw master
  have narrow := ((g.polished.feeds k v).post (J := (W).reader.heart) h.scales h.1).beam gw master
  rw [mul_comm x r] at narrow
  have complete : (P.wide.plate U k F m).Complete k :=
    fun _ hj => (l.lights k).ready.complete k hj
  obtain ⟨f,k⟩ := (g.lights k).ready.widen complete b z master wide narrow
  exact ⟨f, fun v => k (h.wrapped a c v)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular
