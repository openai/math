module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Thermostat
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Delicious
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable

import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnShore

/-!
# Transferring calibration

At a viable unary `Solo` appointment and any fitted deck, the ranked
raw law at white widths computes genuine stationary volume divided by the year toll.

Both stations have positive laws; we must identify the ranked raw volume.
Compare full-plate quotes on a sample ord-mark, via return.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply PIT Emission XP Filter
open scoped Ac _root_.Topology
set_option autoImplicit false

private lemma price {B : Bench} {p : Lamp B} (bal : p.Balanced) (X : B.N) :
    p.ν ((⊤ : p.Cut X).defect ⊥) = p.cost.rank X := by
  have h : (⊤ : p.Cut X) ≤ (p.τ.app (p.eval X)).ker := by
    rw [bal.dark, Mor.ker_zero]
  rw [Lamp.Shade.cost_inside_bot p h, Length.sb_top, bal.factor, one_mul,
    p.eye.len_eval, bal.scale, one_mul]
  rfl

private lemma full_quote {I : Type} {s : PIT.Station I} {M : Machine I} {p : Lamps M}
    (pad : s.pad = 0) (bal : ∀ i, (p i).Balanced)
    {vol} (pos : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol)
    {x A m} (h : OrdMark s x A m) :
    Tendsto (plateQuote s (⊤ : Plate p) ⊥ A m) s.U.f (𝓝 (vol (fun c => x c))) := by
  have t : Tendsto (fun i => (A i).widthR) s.U.f (𝓝 (fun c => (x c : ℝ))) :=
    tendsto_pi_nhds.mpr fun c => (Rat.continuous_coe_real.tendsto _).comp
      (tendsto_pi_nhds.mp (h.width.to_approach pad).tendsto c)
  obtain ⟨R, _, _, test⟩ := h.toMark.test
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_, _, _, ck⟩ := pos.checks R (ε/2) 1 (half_pos he) one_pos
  filter_upwards [test, ck, Metric.tendsto_nhds.mp ((pos.continuous.tendsto _).comp t)
    (ε/2) (half_pos he)] with i test c d
  apply (dist_triangle _ (vol (A i).widthR) _).trans_lt
  rw [← add_halves ε]
  refine add_lt_add_of_le_of_lt ?_ d
  rw [Real.dist_eq]
  change |(p i).ν ((⊤ : (p i).Cut ((M.book i).v (A i))).defect ⊥) / _ - _| ≤ _
  rw [price (bal i)]
  exact c.rank test.1

private lemma cool
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
    {c : Calendar x b y} {G m n p} (ac : Accord c G m n p)
    {raw}
    (heat : Positive V n.kit G n.scale (y.machine n).book (fun j => (y.lamp n j).cost) raw)
    {vol : Qty → ℝ} (price : ∀ z, G.White z → raw (fun c => z c) = vol z)
    (live : ∀ z, G.White z → 0 < vol z) :
    Cuisine.Calories (m.station U G) (x.lamp m) (fun z => vol z / p) := by
  obtain ⟨raw', cool⟩ := ac.old.positive
  apply Cuisine.Calories.of_positive cool rfl one_pos
  · exact tendsto_const_nhds.congr (fun i => (ac.oldLamp i).scale.symm)
  · exact fun z white => div_pos (live z white) ac.pos
  intro z white
  rw [one_mul, ← price z white]
  obtain ⟨_, _, mark, -⟩ := ac.old.toAdjusted.sample_fixed Usage.empty white
  exact tendsto_nhds_unique (ac.dial.limit .top .bot
    (fun _ _ => full_quote rfl ac.newLamp heat) _ _ mark)
    (full_quote rfl ac.oldLamp cool mark)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] [Desk W] [CableKit]

theorem thermostat
    (actual : ∀ D : Donor W, (D.plate D.pol).Caloric)
    (kelvin : ∀ D : Donor W, (D.plate D.pol).Delicious) :
    Thermostat W where
  actual := actual
  rank {P _ _ _ _ _ _} v src unary := by
    obtain ⟨k⟩ := v.duty.raise src
    obtain ⟨_, heat, warm, price⟩ := kelvin P.toDonor P.t k.e k.n
      k.tgt.wide k.tgt.ok k.tgt.under v.fits k.tgt.covers unary
    rw [← _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.slotScale_single P.vol unary]
    exact cool (k.accord v.duty src) heat (fun z _ => price z)
      (fun z white => by rw [← price z]; exact warm z white)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
