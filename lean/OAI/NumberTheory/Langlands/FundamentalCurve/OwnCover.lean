module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Intervals
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
public import OAI.NumberTheory.Langlands.WireSys.NoReduction
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Ample
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActDeck
import OAI.NumberTheory.Langlands.ScalarQuotient
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous

/-!
# Own-group cover (`fc:C:cover`)

In the balanced case without proper reduction, any deck homomorphism
must be onto. Indeed otherwise the splitting's coset reading descends,
giving a forbidden reduction. We apply this at a level already obtained
by continuation; take a quotient level to conclude.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open ArithmeticIntersections Transverse WireSys Function
open scoped Ac

attribute [local instance 90] polishSpace_of_lc

section

variable {C : Ac} [Tensor C] {S : WireSys C} {Y : C}
  {K : Type} [Group K] {G : Type} [MeasurableSpace G]

private theorem label_fix (a : S.SubRightAct K) (s : Set K)
    (v : a.sub.sys.Label Y G) :
    (a.fix s).HasLabel (a.sub.incl.label v) ↔
      ∀ k ∈ s, (a.action.act k).label v = v := by
  constructor
  · intro h k hk
    refine Meter.ext fun E _ => ?_
    have e := ((a.mem_fix).mp (h E)).2 k hk
    change a.eval k (a.sub.incl (v.cell E)) = _ at e
    rw [a.eval_incl] at e
    apply a.sub.incl.injective; exact e
  · intro h E
    refine a.mem_fix.mpr ⟨a.sub.hasLabel_incl v E, fun k hk => ?_⟩
    change a.eval k (a.sub.incl _) = _
    rw [a.eval_incl]
    exact congrArg (fun v => a.sub.incl (Meter.cell v E)) (h k hk)

end

section

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {S : WireSys C} {U : S.Sub}
  {T T' : WireSys D} {F : TFun C D} {X : D} {Y : C}
  [T.Attained] [T'.Attained] [T.Independent] [T'.Independent] [S.Independent]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K]

private theorem onto_deck
    (a : S.SubRightAct K) [a.sub.sys.Attained]
    (le : U ≤ a.sub) (fix : a.fix Set.univ = U) (hc : a.action.IsContinuous)
    (j : T.Emb T') (f : U.sys.EmbOver F T) (g : a.sub.sys.EmbOver F T')
    (sq : ∀ {Z} (x : U.sys.pred Z), j (f x) = g (Sub.inclusion le x))
    {q : U.sys.Label (Y ⊗ₒ Y) G} (hq : U.sys.IsCocycle Y q)
    {p : T.Label (X ⊗ₒ X) G} (hp : T.Balanced X p) (h : NoReduction p)
    {r} (hr : T.Connects X _ p (f.pairLabel q) r)
    {v : a.sub.sys.Label Y G}
    (hv : a.sub.sys.Splits Y ((Sub.inclusion le).label q) v) :
    ∃ φ : K →ₜ* G, a.action.HasDeck v φ ∧ Surjective φ := by
  have e (Z) (w : U.sys.Label Z G) :
      a.sub.incl.label ((Sub.inclusion le).label w) = U.incl.label w := Meter.ext fun _ _ => rfl
  have he := (label_fix a Set.univ v.edge).mp (by
    rw [fix, ← (show _ = v.edge from hv), e]
    exact U.hasLabel_incl q)
  have hy : 0 < a.sub.sys.mass Y := hq.pos
  obtain ⟨φ, hd⟩ := a.action.exists_hasDeck hc v hy (fun k => he k trivial)
  refine ⟨φ, hd, ?_⟩
  have hz : 0 < T'.mass (F Y) := by rwa [← g.mass_eq]
  obtain ⟨u, hu, hu'⟩ := (hr.emb j).transport
    (Emb.split_across _ _ _ _ sq hv) hz

  let H : Subgroup G := φ.toMonoidHom.range
  have : IsClosed (H : Set G) := (isCompact_range φ.continuous).isClosed
  refine h.of_cross hp j hu (v := g.label v)
    (j.hasLabel_range.mpr ⟨_, hu'⟩) hz H ?_
  intro c mc inv
  have step (k) : (a.action.act k).label (v.map c mc) = v.map c mc := by
    rw [Emb.label, Meter.push_map, ← Emb.label, hd]
    apply (v.read_map _ _ |>.map c mc).eq (v.read_map c mc)
    exact Filter.Eventually.of_forall (fun x =>
      inv x ⟨(φ k)⁻¹, k⁻¹, map_inv φ _⟩)
  have hx := (label_fix a Set.univ (v.map c mc)).mpr fun k _ => step k
  rw [fix] at hx
  obtain ⟨w, hw⟩ := hx.exists_lift
  have hw' : (Sub.inclusion le).label w = v.map c mc :=
    a.sub.incl.label_injective ((e _ w).trans hw)
  refine j.hasLabel_range.mpr ⟨f.label w, ?_⟩
  rw [EmbOver.label, EmbOver.label, ← Meter.push_map, ← hw']
  exact Meter.ext (fun _ _ => sq _)

end

variable [WireIntervalAPI] [BaseStrongAPI]

private theorem ampleOwn (B : Base) [B.Valid] [B.R.NeutralTensor]
    (U : B.R.wires.Sub) (c : Bool) : (U.horiz c).Ample := by
  have mass : U.sys.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  apply (WireIntervalAPI.valid B U c).ample
  rw [mass]
  exact (BaseStrongAPI.strong B).universal

/-- Splitting on a cover with same group, for a balanced effective scalar cocycle. -/
public theorem own_cover [LevelAPI] [SplitLevelAPI]
    (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {c : Bool} {X : (B.D.sub.horiz c).R.G}
    {p : (B.D.sub.horiz c).R.wireSys.Label (X ⊗ₒ X) G}
    (hp : (B.D.sub.horiz c).R.wireSys.Balanced X p) (h : NoReduction p) :
    ∃ n : PrimeMotion B.P G, n.IsLevel ∧ n.retained ∈ Filter.cofinite ∧
      IsCover B n.D ∧ SplitsIn B p n.D.sub := by
  have : B.D.sub.sys.Attained := B.scalar_isLevel.attained
  obtain ⟨Y, q, hq, r, hr⟩ := (ampleOwn B ..).cocycle_to_wire hp.toIsCocycle
  obtain ⟨H, g, t, s, b, l, n, w, hn, -, hw, has⟩ := SplitLevelAPI.split_level B Y _
    (hq.emb B.D.sub.incl) (B.D.sub.hasLabel_incl _)

  have lift (V : B.R.wires.Sub) [V.sys.Attained] (hd : B.D.sub ≤ V) (v : V.sys.Label Y G)
      (ev : V.incl.label v = w) : V.sys.Splits Y ((Sub.inclusion hd).label q) v := by
    have e : B.D.sub.incl.label q = V.incl.label ((Sub.inclusion hd).label q) :=
      Meter.ext fun _ _ => rfl
    apply V.incl.label_splits.mp
    rw [ev, ← e]
    exact hw
  have hd := hn.cover.extends_scalar.1
  change B.D.sub ≤ n.D.sub at hd
  have := hn.attained
  have := WireIntervalAPI.attained B B.D.sub c
  have := WireIntervalAPI.attained B n.D.sub c
  obtain ⟨v, ev⟩ := has.exists_lift
  obtain ⟨m, hm⟩ := WireIntervalAPI.inclusion B hd (le_refl c)
  let M := (B.D.sub.horiz c).toArithModel
  let N := (n.D.sub.horiz c).toArithModel
  have cont : n.D.fiber.IsContinuous :=
    hn.cover.continuous.comp _ (continuous_const.prodMk continuous_id)
  obtain ⟨φ, deck, surj⟩ := onto_deck n.D.fiber hd hn.cover.fix cont
    m.categoryEmb.toEmb M.catSide (M.rightSide N m)
    (fun x => M.category_square_strict N m _ _ (hm.cut x))
    hq hp h hr (lift _ hd v ev)

  have hf := TimeGroup.TimePreserving.map φ
  obtain ⟨n', hn', tr, cof⟩ := hn.quotient hf (hf.surjective surj)
  have fix : n.D.fiber.fix φ.toMonoidHom.ker = n'.D.sub :=
    ((tr.quotient hn hn').fiber hf).fix_ker
  have hw' : n'.D.sub.HasLabel w := by
    rw [← fix, ← ev]
    refine (label_fix n.D.fiber _ v).mpr ?_
    intro k hk
    change φ k = 1 at hk
    rw [deck k, hk, inv_one]
    exact v.shift_one
  have := hn'.attained
  have hd' : B.D.sub ≤ n'.D.sub := hn'.cover.extends_scalar.1
  refine ⟨n', hn', cof, hn'.cover, WireIntervalAPI.inclusion B hd' le_rfl, ?_⟩
  intro c' m' hm'
  obtain ⟨v', e'⟩ := hw'.exists_lift
  exact (ampleOwn B ..).split_from_wire _ m'
    (fun x => hm'.cut x) hq hr ⟨v', lift _ hd' v' e'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
