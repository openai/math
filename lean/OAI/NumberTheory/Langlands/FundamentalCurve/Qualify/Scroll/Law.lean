module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Feed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Average
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Gap

/-!
# Correlation bridge for the scalar jet law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable (v : Sight B.P D)
variable (t : ℝ) (a : Sample B.P Unit) {A : B.R.N}

theorem rule [GermAPI] (read : ReadsAll B) (act : a.Action)
    (clock : v.θ.1 = Multiplicative.ofAdd v.γ.time)
    (f : Profile Unit) (e : SeedExpr D A) :
    total v.γ f e (fun i => (feed s t i).localProbe a v.γ)
      = v.col (f.pull 1) (ext e) := by
  let g := density v.γ (f.pull 1) (ext e) v.probe
  have h := v.integrable (f.pull 1) (ext e)
  unfold total
  have eq : density v.γ f e (fun i => (feed s t i).localProbe a v.γ) =
      fun z => ∫ k, g (z.1,k) ∂haarProb G := by
    funext ⟨x,_⟩
    let r := scale (x,())
    let b := f (x,()) * r
    change gap ⊤ (e.eval (yrow s v t a x b)) / r =
      ∫ k, gap ⊤ (v.atDepth b (x,k) (ext e)) / r ∂haarProb G
    rw [average s v t a x b read act clock, integral_div]
  rw [eq]
  change _ = ∫ z, g z ∂kappa G
  rw [kappa, integral_fun_fst (fun x => ∫ k, g (x,k) ∂haarProb G),
     kappa, integral_prod g h]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll
