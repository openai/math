module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Basin
public import OAI.NumberTheory.Langlands.AG.StrongDimension
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.Gleam
import OAI.NumberTheory.Langlands.AG.GD.LiftAction
import OAI.NumberTheory.Langlands.AG.GD.WhiskerLine
import OAI.NumberTheory.Langlands.AG.RA.Real
import OAI.NumberTheory.Langlands.PerfectionPullback

/-!
# Arena calibration through a non-perfect stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG AG.Space GD _root_.CategoryTheory

namespace Shape

variable {R : Roster} (S : Shape R)
section
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [Good (pt R.k)]
  [ChernAPI R.k]

variable [ChartDimAPI R.k] [ECyAPI R.k] [ChowPointAPI R.k]
  [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [S.ExhibitLaw] [S.Nominal]

variable [ChowModelAPI R.k] [S.Tidy]


lemma skinAPI : S.SkinAPI := by
  constructor
  intro m l _ h Z X Y Y' f w g sq u p s v hv cy d hd hf G H u₀ p' F P
    cF cP U evp evu e ls len port b hb α ha n hn y hy
  have ca : PerfectQP S.arena := ExhibitLaw.arena
  have ct : PerfectQP (S.trim m) := ExhibitLaw.trim m
  have bb := ExhibitLaw.bridge h
  have cp : PerfectQP (S.atlas l) := bb.domain ct
  have := ca.good
  have := ct.good
  have := cp.good
  have := hf.rep.source
  have := (hf.base sq.flip).rep.source
  have := (hf.base (s.paste_vert sq).flip).rep.source

  -- Choose the perfect models.
  obtain ⟨Z', vz, hz, cz⟩ := exists_pqp_model R.p Z
  obtain ⟨X', vx, w', t⟩ := obtain_pb w vz
  have hx : PerfectEquiv R.p vx := hz.base t.flip
  have sq' := t.paste_horiz sq
  have cx := ct.pullback cz ca.charted sq'
  obtain ⟨u', r⟩ := exists_pqp_lift s bb hx cx hv cy
  have s' := r.paste_horiz s
  rw [evp] at s'

  -- Lift the trimmed action.
  have := cx.good
  have := ChowModelAPI.zariski X
  have := ChowModelAPI.zariski X'
  have := cx.local_perfect R.p
  have := cy.local_perfect R.p
  change P.Cart at cP
  change F.Cart at cF
  have : PerfectLocal R.p H.arr := cP.perfectLocal
  obtain ⟨G', F', V, cF', cV, eV⟩ := cF.exists_lift_perfect hx rfl
  obtain ⟨U', eU⟩ := cV.factor_perfect hx U u' (r.w.symm.trans evu)

  have e' : P.arr ≫ (S.bridgeMap h).arr = U'.arr ≫ F'.arr := by
    rw [e, ← eV, ← Category.assoc, eU]

  -- Lift the lines.
  let ls' := ls.map (linePull V)
  have eu (x) : linePull U' (linePull V x) = linePull U x := by
    rw [← linePull_trans, linePull_eq_of_arr _ U eU]
  have port' (x) (hx : x ∈ ls') : linePull U' x ∈ Cup.port H := by
    obtain ⟨x, hx₁, rfl⟩ := List.mem_map.mp hx
    rw [eu]
    exact port x hx₁
  have el : ls'.map (linePull U') = ls.map (linePull U) := by
    simp [ls', Function.comp_def, eu]
  have hb' : (ls'.map G'.stain).prod = RA.pull w' (RA.pull vz b) := by
    rw [← RA.pull_comp, ← t.w, RA.pull_comp, ← hb, map_list_prod]
    simp [ls', Function.comp_def, stain_pull]

  -- Lift the operation and compare evaluations.
  have := cz.good
  have be := bequiv_of_model hz
  have hf' := be.proper.comp hf
  let α' : Op (vz ≫ f) := α.thenAs be.op rfl
  have ha' : α'.HasDegree (S.dim - d) := by
    simpa only [add_zero] using ha.thenAs be.op_degree rfl
  have hy' : ECy.eval (𝟙 _) y =
      ((S.atlasOp l).thenAs (α'.base (s'.paste_vert sq').flip)
        (show p' ≫ _ = toPt Y' from rfl)).eval (ptClass _) := by
    rw [Op.thenAs_eval _ _ _ (hf'.base (s'.paste_vert sq').flip).rep]
    exact (α.push_eq_iff hf.rep be rfl (s.paste_vert sq).flip (r.paste_vert t).flip evp
      (s'.paste_vert sq').flip _ _).mp hy

  -- Apply perfect calibration; transport the RHS back along the equivalence.
  rw [← el, S.exhibit h sq' s' cz (hz.dimLE hd) (hf'.to_pqp cz ca)
    cF' cP U' e' _ (by simpa [ls'] using len) port' _ hb' α' ha' hn _ hy']
  unfold α'
  rw [RA.integral_thenAs _ _ hf be.proper, RA.integral_equiv_pull]

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [Good (pt R.k)]
  [ChowPointAPI R.k] [CycleAPI R.k] [OpDetectAPI R.k] [ChartedAPI R.k]
  [ArenaLaws R] [S.ExhibitLaw] [S.WeightLaw] [PierAPI R]

open Payload

lemma veranda : S.Veranda where
  arena := ExhibitLaw.arena
  dim := by
    have := S.good_arena
    have h : S.arenaOrient.Strong (-S.dim : ℤ) := (ArenaLaws.strong S).base _
    simpa only [neg_neg] using h.dimLE
  atlas l _ := (PierAPI.facts (bare.valid_here S l) PierAPI.bare_valid).pqp
  tileBase l _ :=
    let h := (S.weight l).valid
    h.fresh.toAiry.tileBase h.charted

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
