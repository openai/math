module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLStructure
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
import OAI.NumberTheory.Langlands.WireSys.PullStrict
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverApprox
import OAI.NumberTheory.Langlands.WireSys.Extend

/-!
# The attained-cut prescription even in the realizing ambient category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys

set_option autoImplicit false

private theorem spectator {C : Ac.{0}} [Tensor C] {M K : Ac.{0}}
    [Abel M] [Abel K] [Tensor M] [Tensor K] [Measured M] [Measured K]
    [TensorMeasured M] [TensorMeasured K] {F : TFun C M} {G : TFun C K}
    (s : WireSquare F G)
    (h : F.Compresses F.wireSys.mass) (d : F.SubquotDense)
    {X} (p : G.wireSys.pred X) :
    s.cut.range.attain.mem p ↔ s.roof.cut.range.Approx (s.lane p) := by
  have : s.cut.range = s.lane.comap s.roof.cut.range := by
    refine le_antisymm ?_ ?_
    · rintro _ _ ⟨x,rfl⟩
      exact ⟨x,(s.lane_cut x).symm⟩
    · rintro _ _ ⟨x,hx⟩
      exact ⟨x,s.lane.injective ((s.lane_cut x).trans hx)⟩
  rw [this, Sub.mem_attain_iff]
  refine s.lane.approx_comap_iff _ (fun A => ?_) (fun q _ => s.lane_surjective q) p
  have := h.neBot
  obtain ⟨Y,e,Z,i⟩ :=
    ((batteryFilter.mass _).and (h.iso_some (d A))).exists
  exact ⟨F Y,Z,((s.lane.mass_eq Y).symm.trans (s.cut.mass_eq Y).symm).trans e,i⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]

/-- A lift of the realization to the fragment model. -/
def FragmentLift (e : T.Realization J) {L : J → T.Level}
    (M : (fragments L).sys.Model) (s : WireSquare M.wire (e.F.seq e.R.genT)) : Prop :=
  s.cut.comp M.cut = e.emb.comp (fragments L).incl

theorem fragment_lift [HasWireExtensions.{0}] (e : T.Realization J)
    {L : J → T.Level} (M : (fragments L).sys.Model) : ∃ s, FragmentLift e M s :=
  M.lift _

/-- An ambient generic cut in a realization belongs to the stage iff approximable
with spectators from the interval category of fragments. -/
theorem DLStructure.reach [B.Valid] [Transverse.BaseStrongAPI]
    (d : T.DLStructure) (e : T.Realization J)
    (L : J → T.Level) (M : (fragments L).sys.Model)
    (s : WireSquare M.wire (e.F.seq e.R.genT)) (lift : FragmentLift e M s)
    {X : B.R.N} (p : (e.F.bundle X).Cut) :
    (∃ q, (T.stages L).mem q ∧ e.cut q = p) ↔
      s.roof.cut.range.Approx (s.lane p) := by
  have := d.laws
  have : s.cut.range = e.emb.image (fragments L) := by
    have hr : (s.cut.comp M.cut).range = s.cut.range := by
      rw [Emb.range_comp, Emb.surjective_iff.mp M.surjective, Emb.image_top]
    rw [← hr, show _ = _ from lift, Emb.range_comp, Emb.range_incl]
  change (e.emb.image (T.stages L)).mem p ↔ _
  rw [(d.stages L).generated, e.emb.image_attain, ← this]
  refine spectator s ?_ M.dense p
  rw [← funext M.cut.mass_eq]
  apply M.compresses
  rw [funext (fragments L).incl.mass_eq]
  exact T.transverse J

theorem DLStructure.fragments_le (d : T.DLStructure) (L : J → T.Level) :
    fragments L ≤ T.stages L := by
  rw [(d.stages L).generated]
  exact Sub.le_attain _

/-- The same attained-cut prescription in any ambient having attainment,
starting with just a square for fragments. -/
theorem DLStructure.extend [B.Valid] [Transverse.BaseStrongAPI] (d : T.DLStructure)
    {K : Ac.{0}} [Abel K] [Tensor K] [Measured K] [TensorMeasured K]
    (G : TFun B.R.N K) (attained : G.wireSys.Attained)
    (L : J → T.Level) (M : (fragments L).sys.Model) (s : WireSquare M.wire G) :
    ∃ f : (T.stages L).sys.Emb G.wireSys,
      f.comp (Sub.inclusion (d.fragments_le L)) = s.cut.comp M.cut ∧
      ∀ {X} (p : G.wireSys.pred X),
        f.range.mem p ↔ s.roof.cut.range.Approx (s.lane p) := by
  have := d.laws
  have := (d.stages L).attained
  have l := Sub.attain_inclusion (d.fragments_le L) (d.stages L).generated.le
  obtain ⟨f, hf, -⟩ := Emb.extend_attain l (s.cut.comp M.cut)
  change f.comp _ = _ at hf
  refine ⟨f, hf, ?_⟩
  have hh : s.cut.range.attain = f.range := by
    have : (s.cut.comp M.cut).range = s.cut.range := by
      rw [Emb.range_comp, Emb.surjective_iff.mp M.surjective, Emb.image_top]
    rw [← this, ← hf, Emb.range_comp, ← f.image_attain, l, Emb.image_top]
  intro X p
  rw [← hh]
  refine spectator s ?_ M.dense p
  rw [← funext M.cut.mass_eq]
  apply M.compresses
  rw [funext (fragments L).incl.mass_eq]
  exact T.transverse J

theorem attained_at [BaseDescentAPI] [Arith.WireAttainAPI]
    (A : Base) [A.Valid] [A.R.NeutralTensor] (F : TFun B.R.N A.R.N) :
    (F.seq (A.R.nInclT.seq A.R.genT)).wireSys.Attained := by
  have := Arith.WireAttainAPI.wires A.descentScope
  unfold TFun.wireSys
  rw [pull_seq]
  exact inferInstanceAs (A.R.wires.pull F).Attained

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
