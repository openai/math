module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar

/-! # Stock at either geometry -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
variable (D b n) in
/-- Pair of fitting deposits — also enough to generate the Check/Demo gear.
Both booths share Buttons and dimensions system. -/
def Equipped :=
    D.dx.Fits b n ∧ D.dy.Fits b n

variable [DG.RoofLaw]

namespace Gears

/-- Common echoed geometry, covering all prize labels. -/
def Stock (w : D.Gears b n) (e : D.Receivers) :=
  w.px.Good ∧ w.py.Good ∧
    ∃ N f,
      (∀ z, w.px.Echo ⟨D.X.dir.old,z⟩ D.A.metal e.fx .direct e.θx N f) ∧
      (∀ z, w.py.Echo ⟨D.Y.dir.old,z⟩ D.A.metal e.fy .direct e.θy N f)

end Gears

/-- Issuance of stocked checks and gear. -/
def CanFile (D : Collar h p S) (b : x.Buttons) (n : ℕ → ℕ) :=
  (∃ e : D.Receivers, e.OK) ∧
  (∀ (w : D.Gears b n) (e : D.Receivers), e.OK → w.Stock e) ∧
  ∀ (tx : h.ex.Daywheel b n m F) (ty : h.ey.Daywheel b n m G),
    tx.Ready U F → ty.Ready U G → D.dx.Quartz tx ∧ D.dy.Quartz ty
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
