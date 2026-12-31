module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Ping
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.TraceAdds

/-!
# Processing the invoice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open DG PIT Keel

section

variable {G : Graph}
  {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {eff : E → Prop} (hf : eff 0)
  (src : D → Prop)
  {ε : ℚ} (h : 0 ≤ ε) (v : ℚ →+ E) (a : ∀ y, 0 ≤ y → eff (v y))

private theorem march_middle :
    (yard.col (file G) 2).comp (march G eff h v a) =
      (Graph.Map.id (G := G)).box (relief.reindex v a) := by
  unfold march Graph.Map.box Graph.col Graph.Map.comp
  congr 1
  funext _ _ e
  cases e <;> rfl

private theorem march_base :
    ((Graph.Map.id G).box (relief.reindex (eff := src) 0 (fun _ _ => le_rfl))).comp
      ((yard.col (file G) 2).comp (march G eff h v a)) =
      (Graph.Map.id G).box (relief.reindex 0 (fun _ _ => hf)) := by
  rw [march_middle, Graph.Map.box_comp]
  congr 1
  have ext (f g : (relief src).Map (relief eff)) (e : f.obj = g.obj) : f = g := by
    cases f; cases g; cases e
    congr 1; funext _ _ _
    exact @Subsingleton.elim (PLift _) _ _ _
  exact ext _ _ (funext fun _ => map_zero v)

end

namespace Pawn

open _root_.CategoryTheory DG PIT Supply Emission Wall Teller Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ}
  {P : Pawn x U F m p}

open Collapse

variable [AngleLaw] (h : P.Fits b n)
  {mode : Seal.Mode} {wage : ((x.scene U F m).sec mode).C.Obj → ℂ} {exact : Prop}
  {g : MvPolynomial (Option F) ℂ} {k : ℝ} {i : ℕ}

-- Composite VP type equalities
set_option backward.isDefEq.lazyProjDelta false

namespace Fits

lemma meet :
    ((h.wave i).col 2).pre (P.t.entrance U F P.a m) = (h.logbook i).seed := by
  change (P.D i).berth.seed.pre ((P.t.entrance U F P.a m).comp
    ((yard.col _ 2).comp (h.parade i))) =
      (P.D i).berth.seed.pre (P.D i).door
  apply congrArg
  exact march_base ((P.Q i).costs.E.zero_mem) _ (h.nonneg i) (P.ρ i)
    (fun _ => (h.aim i).eff)

variable (c : ∀ i, P.Card i mode wage (F.light n) exact g k)

private theorem rail_eq (i) :
    Palm.rail (XP.railPath F) (P.table h.fea) i = (P.Q i).dir.old := P.rail _

theorem salary : Salary F.cone (XP.railPath F) (P.table h.fea) k
    (fun i => (c i).pay h) where
  charge i := (c i).charge h
  funds i := by rw [h.rail_eq]; exact (c i).funds h

theorem contract : Contract mode (XP.railPath F) (P.table h.fea)
    (fun i => ((h.wave i).col 2).pre (P.t.entrance U F P.a m))
    (fun i => (c i).pay h) wage where
  sold i := by
    have t := (h.fits i).sends.sold mode
    rw [h.passbook] at t
    rw [h.rail_eq, h.meet]
    exact t
  tender i := by
    rw [h.rail_eq, h.meet]
    exact (c i).tender h

omit [Serre.Available] [AngleLaw] in
private theorem later {q : ℚ≥0} (pos : 0 < q) :
    ∀ᶠ i in P.J.f, h.hinge i ≤ q :=
  h.limit.eventually (ge_mem_nhds (show (0 : ℚ) < q from pos))

variable [ChimeLaw]

theorem audit :
    Audit (P.table h.fea) h.wave (P.t.twins U F P.a m) (grading exact g)
      (fun i => (c i).pay h) (fun i => (c i).inkmark h) (signAxis F exact) where
  stamp r := ⟨Filter.Eventually.of_forall fun i => (c i).translates h r,
    fun i => (c i).self h r, fun i => (c i).ink h r⟩
  adds i := by
    intro d e z
    unfold Card.inkmark
    rw [add_smul]
    exact (h.drawer i).law.add _ _ _
  drop yes t _ pos := (h.later pos).mono fun i => (c i).drop h t yes
  pass no t := (h.later one_pos).mono fun i => (c i).pass h t no
  steady no _ _ s i := (c i).steady h no s

theorem score [LegacyLaw] [XP.Service] [BookLaw] [Price.InitialAPI]
    [SealLaw] [BUP.Law] [CanvasLaw] [CastLaw]
    (h : P.Fits b n) (j : P.Invoice mode wage (F.light n) exact g k) (z) :
    BP.Score mode (XP.railPath F) (P.t.gadget U F P.a m z) (grading exact g) k wage := by
  let c i := (j i).some
  have run := h.legacy h.fea
  have ok := h.t.valid mode z
  have l : Loop F.cone (XP.railPath F) (P.table h.fea) (F.light n) :=
    ⟨h.ci, inferInstance, inferInstance, run.lot, fun _ => rfl, ok.license.safe⟩
  have xr : P.scene.Ready := h.t.life.polished.valid.ready
  exact (h.audit c).score l (h.salary c) xr (run.sustain z)
    (r := P.t.entrance U F P.a m) ok (h.contract c)

end Fits
end Pawn

open Teller Lab

theorem law [LegacyLaw] [XP.Service] [BookLaw] [Price.InitialAPI]
    [SealLaw] [BUP.Law] [CanvasLaw] [CastLaw] [AngleLaw] [ChimeLaw] :
    Law := ⟨Pawn.Fits.score⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
