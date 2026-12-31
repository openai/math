module
public import OAI.NumberTheory.Langlands.Wires.Running.WindowActive
public import OAI.NumberTheory.Langlands.Aperture
public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.Price.HeartCost

/-! Passive period fee in a single aperture. -/

public section
namespace OAI.NumberTheory.Langlands.Wires.Running.PanelZoom
open Depths DG
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Depths C] [Measured C]
  {W : Wires N C} [W.Rich] {S : Store} {r : W.Running S}
  [QLinear C] [Db.Law] (w : {x : ℝ // 0 < x}) (z : r.PanelZoom w)

local notation "A" => Aperture C w

theorem period_cost {X Y : N} {g : Mor X Y} {d : ℝ}
    (h : W.Period (W.wire.map g) d) (M : A) :
    (Db.price A).cost ((Db.up A).map (((z.act.rightAT g).app M).cat)) =
      2 * (W.rank Y * (len C).h (Aperture.incl M) d) / w := by
  let f : Mor (C := A) _ _ := (z.act.rightAT g).app M
  refine (Price.cost_heart_map (Db.unit_exact A) f).trans ?_
  change (Db.price A).mass ((Db.up A).obj f.ker.obj) + (Db.price A).mass
    ((Db.up A).obj f.range.quot) = _
  rw [Db.up_mass, Db.up_mass, Aperture.len_eq, Aperture.len_eq, ← add_div, two_mul]
  obtain ⟨u, v⟩ := z.ker_coker_action h M
  exact congrArg (· / _) (congrArg₂ (· + ·) u v)

end OAI.NumberTheory.Langlands.Wires.Running.PanelZoom
