module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.PressRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.LetterCoil
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Capture
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.See
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SkyliftGraph

/-! Earning stamps. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle ED Code Torsion Filter Topology
open Matrix
open scoped Ac Space
set_option autoImplicit false
open Var
open scoped Classical

namespace Letterpress

variable {M : ModeAlg} {N C D : Ac.{0}}
variable [Tensor N] [Tensor C] [Abel C] [Tensor D] [Abel D]
variable [Measured C] [TensorMeasured C] [Measured D]
variable {S : Stage M N C} {Λ I : Type} {U : UFrame I}
variable {X : I → C} {r : Negative S X Λ} {z : D} (p : Print U r z)

variable [Fintype Λ] [TensorMeasured D]
variable [LengthComplete C] [Space C] [Space D] [SpaceTensor D]
variable [Phases] [Division] [TorsionData]
variable {τ : BaseToll Λ}

open Skylift

section

omit [LengthComplete C] [Fintype Λ] [Space C] [Space D] [TensorMeasured D] [SpaceTensor D] [Phases]
  [Division] [TorsionData] in
private lemma graph {free bid} (h : p.Ready τ free bid) (w)
    {f g} (a : (press p w).Goes (press p w) f g)
    (ideal : ∀ i, Print.Ideal ((r.tray i).s.word w) two (f i).graph) :
    bid w two 0 g.graph := by
  rw [←a.graph]
  refine h.price w two _ ideal 0 1 ?_
  unfold Print.Mass
  have h i k :
      rk ((((press p w).col two).gr i).cut k |>.push (f i).graph) =
      rk ((w.grade (p.G i)).split.block k) := a.graph_rank i k
  change Tendsto (fun i => ∑ k, |rk ((((press p w).col two).gr i).cut k |>.push (f i).graph) - _|) _ _
  simp [h]

end


variable [Abel N] [Space N]
variable [PhaseLaws] [UnaryLaws] [TorsionLaws] [Random.API] [SurveyLaw]

lemma stamp (e : Exhibition Λ X z)
    (lit : Lit U r τ) (weight : Weighed p τ)
    (hl : p.hub.Linear) (h : p.Ready τ e.free e.bid)
    (hc : e.cell = p.cell) (hlnd : e.land = p.land) (ht : e.toll = wordToll τ) :
    e.Stamped N := by
  rw [←cell_eq] at hc
  rcases e with ⟨_,_,_,free,bid⟩; dsimp only at hc hlnd ht h; subst_vars
  obtain ⟨c,foc,port,pair⟩ := lit p.Z p.G h.ker h.dom
  have cap w := captures (press p w) (foc w) (weight w) hl
  choose b F tbl using fun w => (cap w).tableau
  choose v hv using fun w l => ((tbl w).display l).showpiece
  choose pre vd scan using fun w i => (port w i).parked
  let e : Exhibition Λ X z := ⟨wordToll τ,cell p,p.land,free,bid⟩
  let s : Stamp N e := ⟨pre,b,F⟩
  have play (w) {J : Type} [Fintype J] (q : Hull.Query (Lane w) J)
      (hq : q.Good 0) (hd : ∀ l, q.Good (wordToll τ w l)) :
      s.scanner w J q = p.land w _
        (samples (probes (c w) q.p q.degree q.u) q.pt) := by
    change Hull.merge _ _ (fun l => (b w l).scanner J q) = _
    simp only [fun l => (hv w l).scan q hq hd]
    exact (press p w).assemble (key r w) _ _

  change e.Stamped N
  refine ⟨s, ⟨?_,fun w l => (hv w l).bundle, fun w l => (hv w l).rate,
    coil (fun w => (foc w).valid) pair tbl,
    fun w => (tbl w).restrict, ?_, ?_, ?_, ?_⟩⟩
  · intro w i
    exact ⟨(vd w i).marker,(vd w i).foil,
      fun _ _ m a => h.ideal _ _ _ _ ((vd w i).budget _ _ m a)⟩
  · intro w J _ q hq hd
    rw [play w q hq hd]
    exact congrArg (p.land w _) (funext fun i => scan w i q hq)
  · intro w a
    exact graph p h w ((press p w).goes_scalar hl a) (fun i => (port w i).scalar a)
  · intro w l a
    obtain ⟨g,b,e⟩ := ((tbl w).display l).mount a
    exact ⟨g,e,fun m _ ⟨x,hx,f⟩ => f ▸ (b.blockwise (key r w)).block m hx,
      graph p h w b (fun i => (port w i).slide ..)⟩
  · intro w J _ q hq hd
    rw [play w q hq hd]
    refine h.price _ _ _ (fun i => (port w i).sample q hq) _ q.degree ?_
    simp only [Print.Mass, Int.cast_add]
    exact (cap w).expense q hq hd

end Letterpress

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
