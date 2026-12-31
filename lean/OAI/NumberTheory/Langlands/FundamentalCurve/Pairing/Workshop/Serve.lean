module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Accredit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs.SeedDescend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Workshop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

/-! # Services from marker and setup rules -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [K.G.Top]
variable {m : Metering K} {o : K.G.Retained}

namespace Workshop
open Context Shadow

variable (w : Workshop m)
include w in
private theorem obtain_seed (o : K.G.Retained) :
    ∃ C, K.g.Packs K.s C ∧ K.unaryStage.OrbitGates 1 K.s o C.clock.r := by
  have := w.enabled.valid.play
  obtain ⟨r,h⟩ := w.localizes.orbit_gates w.loci o
  obtain ⟨C,hc,hp⟩ := w.seeds r fun i j hij => by
    obtain ⟨u,v,hv⟩ := h.coprime hij
    exact ⟨u,v, by rw [mul_comm _ u, mul_comm _ v,hv]⟩
  exact ⟨C,hp, by rw [hc]; exact h⟩

open PrimeSpectrum

omit [Points k] [K.G.Top] in
private theorem gates_match {D : Display k} {M : Marks K.G.Pt D}
    (x : D.Obj (Opposite.op K.unaryChart))
    (hx : ∀ a, (M.ord a).on (unaryTest K x) = K.unaryStage.unaryIdeal 1 K.s a)
    {r} (gates : K.unaryStage.OrbitGates 1 K.s o r) :
    Markings.Matches (fun i => M.patch (o.slot i)) (unaryTest K x) r := by
  intro i
  change _ = affD ((M.ord (.baseOn (o.slot i))).on (unaryTest K x))
  rw [← affD_span_singleton, hx]
  have he := gates.radical i
  exact le_antisymm ((affD_le_iff ..).mpr (Ideal.le_radical.trans he.le))
    ((affD_le_iff ..).mpr (Ideal.le_radical.trans he.ge))

variable [HaveComponent k]
include w

theorem serve_stack (h : K.g.SingleRules K.s)
    (oRules : K.g.SingleOrderRules K.s)
    (sees : K.g.Sees K.s) (setup : K.g.XSetupRules K.s)
    (o) : StackService m o := by
  have := w.enabled.valid.play
  refine ⟨oRules,sees,setup,w.enabled,?_⟩
  obtain ⟨C,p,g⟩ := w.obtain_seed o
  have hm : (K.g.xMarks K.s o).Matches (K.g.origin _) C.clock.r :=
    gates_match (M := K.g.single K.s) _ h.single_on g
  exact w.enabled.valid.authorize (x := (K.g.origin _).data)
    w.settled (setup.good _) (sees.xVisible 1)
    (fun i => ⟨(K.g.stage _).recordChart.step i, by rw [Record.Chart.base_step]; rfl⟩)
    p g hm (p.approved_stack w.enabled.valid.op hm)

theorem serve_curve (h : K.g.CurveRules K.s)
    (oRules : K.g.OrderRules K.s)
    (sees : K.g.SeesCurve K.s) (setup : K.g.SetupRules K.s)
    (o) : CurveService m o := by
  have := w.enabled.valid.play
  have := h.tubeLaw false
  refine ⟨oRules,sees,setup,h.playable,h.tubeLaw _,w.enabled,?_⟩
  obtain ⟨C,p,g⟩ := w.obtain_seed o
  have hm t : (K.g.cMarks t K.s o).Matches (K.g.board _ _ _) C.clock.r :=
    gates_match (M := K.g.line t K.s true) _ (h.line_board t true) g
  intro t
  exact w.enabled.valid.authorize (x := (K.g.board t true _).data)
    w.settled (setup.cGood t o) (sees.yVisible t true 1)
    (fun i => ⟨K.g.boardRow i, congrArg CommAlgCat.ofHom (K.g.coeff_boardRow _)⟩)
    p g (hm _) (p.approved_curve w.enabled.valid.op (hm false) t _ (hm t))

end Workshop
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
