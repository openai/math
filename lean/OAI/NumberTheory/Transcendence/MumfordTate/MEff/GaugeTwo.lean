module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GaugeEnum
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.LineAPI
public import OAI.NumberTheory.Transcendence.Eff.MatrixESA

/-! # Semidecision specialized to two cells and the Tate character -/

public section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

variable [ESABase] [GaugeLaw]

private lemma three :
    Can (EFIELD K, ALL s : K →+* ℂ, esaC (⇑s) ⟶ₑ
      INPUT x y z : DGaugeVertex s,
      ALL P : GL x.n ℂ × GL y.n ℂ × GL z.n ℂ → Prop,
      esa P ⟶ₑ semi (∀ g, P (x.gl g, y.gl g, z.gl g))) := by
  eff_intro' K s x y z P
  let v : Fin 3 → DGaugeVertex s := fun i => if i = 0 then x else if i = 1 then y else z
  eff_have : getE v
  · unfold v
    eff
  eff_apply GaugeLaw.can K s (Fin 3) v (fun w => P (w 0, w 1, w 2))
  all_goals esa_eff

omit [ESABase]
variable [AnSA] [BettiCompute] [CellAPI] [FullMapAPI]

/-- Two vertices and the Lefschetz character. -/
class GaugeTwo : Prop where
  can : Can (EFIELD K, ALL s : K →+* ℂ, esaC (⇑s) ⟶ₑ
    INPUT x y : DGaugeVertex s,
    ALL P : GL x.n ℂ × GL y.n ℂ × GL Unit ℂ → Prop,
    esa P ⟶ₑ semi (∀ g, P (x.gl g, y.gl g, (GSys.lefschetz s).T g)))

private lemma via :
    Can (EFIELD K, ALL s : K →+* ℂ, esaC (⇑s) ⟶ₑ
      INPUT x y : DGaugeVertex s,
      ALL P : GL x.n ℂ × GL y.n ℂ × GL Unit ℂ → Prop, esa P ⟶ₑ
      ECELL K X, ALL (_ : X = Cell.single (Gm K)),
      semi (∀ g, P (x.gl g, y.gl g, (GSys.lefschetz s).T g))) := by
  eff_intro' K s x y P X e
  eff_have : baseExact (Sp.pt s)
  · eff_intro r
    rw [Sp.toRingHom_pt]
    eff_apply AnCore.toExact
    esa_eff
  eff_obtain b _ : FIND _b : Module.Basis Unit ℚ (X.HB (Sp.pt s) ℚ 1), True
  · eff_search
    · subst X; exact ⟨Gm.hbBasis (Sp.pt s) ℚ, trivial⟩
    · eff
    · eff
  rw [← show X.gsys s _ b = GSys.lefschetz s from by subst X; exact GSys.gsys_Gm s b]
  eff_apply three K s x y (DGaugeVertex.pack _ _ b) P
  all_goals eff

theorem GaugeTwo.assemblyStep [LineAPI] : GaugeTwo where
  can := by
    eff_intro' K s x y P
    eff_apply via K s x y P (Cell.single (Gm K)) rfl
    all_goals eff

end OAI.NumberTheory.Transcendence.Effective
