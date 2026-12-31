module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Vault
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.LevelSetupAPI
public import OAI.NumberTheory.Langlands.ResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.PostIso
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Vaulting arbitrary tower heights from Lie levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith FundamentalCurve Tower ED Filter Topology

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [B.Valid] [T.Valid] (hs : B.heightScalar.Valid)
include hs

private lemma lie [BaseFormCompleteAPI] [FixedAPI] [LevelSetupAPI]
    (q : LieQuotient T.K) : Vault (Level.lie q) := by
  let := B.formComplete
  obtain ⟨_,_,h⟩ := (Valid.level q).exists_runSetup_of_full
  have e := FixedAPI.claims B.exists_ec h hs
  intro d _ U z hz
  obtain ⟨A,r⟩ := e.approximates false U z fun x => by rw [e.height]; exact hz x
  exact ⟨A, fun n => ⟨r.horizontal n,r.rank n _,r.nonneg n⟩, r.vec, r.gram⟩

variable [Division.Laws] [PencilExtension.{0}]
    [BasedLiftAPI false] [BasedUniqueAPI] [TowerCompletionAPI] [HorizontalAPI]

private lemma higher {L K : T.Level} (hle : L ≤ K) {d : Type} [Fintype d]
    {U : Width d} {z} (h : Image L U z) : Image K U z := by
  have v := L.horiz_good false
  have w := K.horiz_good false
  obtain ⟨m, hm⟩ := WireSys.Sub.exists_inclusion (Level.sub_le hle)
    le_rfl v.toValid w.toValid
  have a := WireSys.Sub.based_similarity hs m
  obtain ⟨A, ha, l⟩ := h
  have j n := a.horiz (ha n).horiz
  refine ⟨fun n => (A n).post m.bundleAF,
    fun n => ⟨j n, (a.rank _).trans (ha n).rank, ?_⟩, ?_, ?_⟩
  · let i := ((hm.iso_realize v.toValid w.toValid (A n)).app (Set.mem_univ U)).some
    exact (w.strong.dNeg _ _).symm.trans ((Bundle.dNeg_iso _ _ (B.R.obj.iso i.symm) _).trans
      ((v.strong.dNeg _ _).trans (ha n).pos))
  · intro x
    refine (l.vec x).congr fun n => ?_
    have e := hm.hvec hs v.toValid w.toValid (ha n).horiz x
    erw [L.D.sub.coe_hvec _ _ (ha n).horiz, K.D.sub.coe_hvec _ _ (j n)] at e
    exact e
  · intro x y
    exact (l.gram x y).congr fun n => by
      simpa using! (a.gram_post (ha n).horiz x y).symm

theorem crown [FixedAPI] [LevelSetupAPI] (c : T.CoherentHeight) (L : T.Level) :
    Vault L := by
  cases L with
  | lie q => exact lie hs q
  | full =>
    intro d _ U z hz
    let e := Pi.basisFun ℂ d
    let g i : T.height := ⟨_,hz (e i)⟩
    choose f hf tf using fun i => mem_closure_iff_seq_limit.mp (c.dense (g i))
    let u n := e.constr ℂ (fun i => (f i n).val)
    refine Image.limit (u := u) (WireSys.Sub.scalar_valid _ hs _) (fun n => ?_) ?_
    · choose q hq using fun i => hf i n
      refine higher hs (Level.le_full _) (lie hs (Finset.univ.sup q) U _ fun x => ?_)
      rw [← e.sum_repr x]
      simp_rw [map_sum, map_smul]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      rw [show u n (e i) = _ from e.constr_basis ..]
      exact c.mono (show q i ≤ _ from Finset.le_sup hi) (hq _)
    · intro x
      rw [← e.sum_repr x]
      simp_rw [u, map_sum, map_smul, e.constr_basis]
      exact tendsto_finsetSum _ fun i _ =>
        ((continuous_subtype_val.tendsto _).comp (tf i)).const_smul _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
