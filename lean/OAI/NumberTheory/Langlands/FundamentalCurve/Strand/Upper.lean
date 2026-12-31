module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Upturn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Upright
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr.LineMono

/-! Vertical categories and horizontal axes on one index. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith WireSys Vertical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {a b : Mode} {L M : T.Level} {S : Vertical.Scene x L a}

private lemma upright_gen [Subsingleton I] (g : S.Good) :
    S.F.FormGenerates false := by
  have : S.line = 0 := by
    funext i
    have : i = 0 := by ext j; exact False.elim (j.2 (Subsingleton.elim ..))
    rw [this]; exact g.lines.zero
  refine ⟨g.generates.generic, ?_⟩
  intro _ M
  obtain ⟨X,e,h⟩ := g.generates.forms M
  rw [this, LineExpr.eval_zero] at h
  exact ⟨X, h⟩

variable [B.Valid] [T.Valid] [TowerCompletionAPI] [ResolutionAPI false]

/-- The horizontal wire presentation in the product system. See `upright_cut`. -/
abbrev standard (L : T.Level) (x : I) := (T.axis x).comp (upright L)

variable [T.ProductLaws]

omit [B.Valid] [T.Valid] [TowerCompletionAPI] [ResolutionAPI false] in
private lemma stage_single [Subsingleton I]
    {X} (p : T.unary.pred X) :
    (T.stages (fun _ : I => L)).mem (T.axis x p) ↔ L.D.sub.mem p.val := by
  rw [Tower.mem_stages]
  constructor
  · exact fun h ↦ (T.axis_stage ..).mp (h x)
  · intro hp y
    rw [Subsingleton.elim y x, T.axis_stage]
    exact hp

private lemma range_same [Subsingleton I] (g : S.Good) :
    (standard L x).range = S.emb.range := by
  apply le_antisymm
  · intro X p hp
    obtain ⟨q,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := (horiz_valid L).full q
    apply (g.shows _).mpr
    erw [Emb.comp_app, upright_cut, stage_single]
    exact q.property
  · intro X p hp
    obtain ⟨q,rfl⟩ := T.axis_surjective x p
    have h := (g.shows _).mp hp
    rw [stage_single] at h
    refine ⟨(L.horiz false).cut ⟨q.val, h⟩, ?_⟩
    erw [Emb.comp_app, upright_cut]
    rfl

variable [BasedUniqueAPI] [BasedLifts]

theorem single_axis [Subsingleton I] (g : S.Good) :
    Identified (standard L x) S.emb := by
  refine identify (horiz_valid L).generates (upright_gen g) (range_same g) ?_
  intro _ p q h
  rw [upright_d]
  refine ((g.degree q).trans ?_).symm
  unfold Tower.Screen.see
  erw [← h, Emb.comp_app, T.d_axis]
  rfl

/-- The identification commutes with the action and level changes (even into
a scene of several axes if given a map from one horizontal). -/
theorem upright_track [BasedTestAPI] [LevelCoverAPI]
    {U : Vertical.Scene y M b} {hl : L ≤ M} {ha : a ≤ b}
    {m : Move T x y} {f} (c : S.Tracks U hl ha m f)
    {v : L.Z} (h : TimeGroup.map L.proj (m.shift x) = v)
    {s t} (hs : FitsCuts (standard L x) S.emb s) (ht : FitsCuts (standard M y) U.emb t)
    {i : BasedMap (L.horiz false).F (M.horiz false).F}
    (hi : L.D.sub.IsInclusion M.D.sub i) :
    Solo (s.toBasedTMap.seq f)
      (((gust v).seq i.toBasedTMap).seq t.toBasedTMap) := by
  apply solo _ _ (horiz_valid L).generates
  intro _ p
  simp only [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut]
  apply U.see_injective
  rw [c.cut]
  unfold Tower.Screen.see
  erw [ht, hs]
  rw [m.emb_eq]
  simp only [standard, Emb.comp_app]
  erw [upright_level L hi, T.act_axis, T.reindex_axis, m.maps, upright_act L h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
