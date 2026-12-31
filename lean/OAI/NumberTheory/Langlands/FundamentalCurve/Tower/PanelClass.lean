module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PanelAct
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ClassifyAct
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.OfScalar

/-!
# Scalar cocycle classification via the full action
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open MeasureTheory.Langlands

open ArithmeticIntersections WireSys WireSys.Sub
open scoped Ac

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {c d : Bool} [TowerAPI] [WireIntervalAPI]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]

theorem Level.interval_attained (L : T.Level) (d : Bool) :
    (L.D.sub.horiz d).R.wireSys.Attained := by
  have := L.attained
  exact WireIntervalAPI.attained B _ _

theorem scalar_interval_attained (B : Base) [B.Valid] [B.R.NeutralTensor] (c : Bool) :
    (B.D.sub.horiz c).R.wireSys.Attained := by
  have : B.D.sub.sys.Attained := B.scalar_isLevel.attained
  exact WireIntervalAPI.attained B _ _

theorem Level.panel_attained (L : T.Level) (P : L.ScalarPanel c d) : P.sys.Attained := by
  have := L.interval_attained d
  exact inferInstanceAs (((L.D.sub.horiz d).R.wireSys.pull _).Attained)

variable {X : (B.D.sub.horiz c).R.G} {p : (B.D.sub.horiz c).R.wireSys.Label (X ⊗ₒ X) G}

theorem Level.canSplit_panel (L : T.Level) (P : L.ScalarPanel c d)
    (hs : SplitsIn B p L.D.sub) :
    P.sys.CanSplit X (P.emb.label p) := by
  let := polishSpace_of_lc G
  have := L.interval_attained d
  apply (((L.D.sub.horiz d).R.wireSys.pullEmb P.m.gT).canSplit_iff (fun x => ⟨x,rfl⟩)).mp
  apply Eq.mpr _ (hs.split P.inc)
  apply congrArg ((L.D.sub.horiz d).R.wireSys.CanSplit _)
  exact Meter.ext fun _ _ => rfl

variable [IntervalSplitAPI]

theorem canSplit_panel_lie (T : Tower B) [T.Valid]
    (hp : (B.D.sub.horiz c).R.wireSys.IsCocycle X p) :
    ∃ q : LieQuotient T.K, ∀ d (P : (Level.lie (T := T) q).ScalarPanel c d),
      P.sys.CanSplit X (P.emb.label p) :=
  (T.interval_split_lie hp).imp fun _ hs _ P => Level.canSplit_panel _ P hs

theorem classify_cocycles (T : Tower B) [T.Valid] [PolishSpace G]
    (P : (Level.full (T := T)).ScalarPanel c d)
    (a : P.sys.RightAct (Level.full (T := T)).K)
    (ha : Level.full.ActsOnPanel P a) :
    P.emb.Classifies (a.HasDeck (G := G)) := by
  have := scalar_interval_attained B c
  have := Level.full.panel_attained P
  apply a.classifies P.emb (P.range_fix ha T.range_ofScalar) (Level.full.panel_continuous P a ha)
  · intro X p hp
    obtain ⟨H, g, t, s, b, l, m, hm, -, -, -, h⟩ := IntervalSplitAPI.continuation B hp
    obtain ⟨_, hf⟩ := Valid.exists_proj (T := T) m hm
    exact Level.full.canSplit_panel P (h _ T.complete.attained (hf.quotient hm).sub_le)
  · intro φ
    obtain ⟨X,u,hp,hu⟩ := T.realizes_deck φ
    refine ⟨_, P.spot.label u, (P.spot.mass_eq X) ▸ hp, fun k => Meter.ext fun D hD => ?_⟩
    rw [Emb.cell_label, Meter.shift, Meter.cell_map _ hD]
    change a.act k (P.spot (u.cell D)) = P.spot (u.cell _)
    rw [ha k _]
    apply congrArg P.spot.app
    simpa [Meter.shift, Meter.cell_map _ hD] using! congrArg (Meter.cell · D) (hu k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
