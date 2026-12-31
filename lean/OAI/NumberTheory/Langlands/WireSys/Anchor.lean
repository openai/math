module

public import OAI.NumberTheory.Langlands.WireSys.CocycleProbe

/-!
# Anchor lemma

Three splittings with a common shift symmetry over the base. If one small event
on both mixed edges out of the anchor is well-approximated in the base, then
the opposite edge belongs to the base.
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open scoped Ac

attribute [local instance 90] polishSpace_of_lc
universe v

variable {C : Ac.{v}} [Tensor C] {S T : WireSys C}
  [T.Independent] [T.Attained] [S.Independent] [S.Attained]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G] {X Y : C}
  (eff : EffectiveTheorem.{v}) (f : S.Emb T) (hX : 0 < T.mass X)

include eff hX

/-- Testing invariance on the ambient system instead of the root. -/
theorem anchor_invariants
    (u : T.Label X G) (hu : u.law = haarProb G) (he : f.range.HasLabel u.edge)
    (x : T.pred Y) (hx : (f.hullLabel u).mem x)
    (hinv : ∀ g : G, ∃ d : T.Emb T, d.comp f = f ∧ d.label u = u.shift g ∧ d x = x) :
    f.range.mem x := by
  let R := f.hullLabel u
  let e := f.toHullLabel u
  have ei : R.incl.comp e = f := f.incl_comp_toHullLabel u
  obtain ⟨p,hp⟩ := f.hasLabel_range.mp he
  change T.Splits X (f.label p) u at hp
  have hb := f.label_balanced.mp (hp.balanced hX hu)
  have hr : IsRoot e X p := hp.isRoot_toHullLabel hb.pos
  let a := (f.hullLabel_has u).lift
  have ai : R.incl.label a = u := Sub.HasLabel.incl_lift _
  have ha : R.sys.Splits X (e.label p) a := hp.toHullLabel
  rw [← ei, Emb.range_comp]
  refine R.incl.image_mem (hr.invariants eff hb (⟨x,hx⟩ : R.sys.pred Y) ?_)
  intro h h0
  have ha' := ha.emb h
  rw [← Emb.comp_label, h0] at ha'
  obtain ⟨g,hg⟩ := ha.exists_shift ha' hX
  obtain ⟨d,df,du,dx⟩ := hinv g
  have key : R.incl.comp h = d.comp R.incl := by
    refine e.eq_of_hullLabel a (hr.gen ha) ?_ ?_
    · rw [Emb.comp_assoc, h0, Emb.comp_assoc, ei, df]
    · rw [Emb.comp_label, Emb.comp_label, ← hg, ai, du]
      exact (Meter.push_shift ..).trans (congrArg (·.shift g) ai)
  apply R.incl.injective
  exact (congrArg (fun k : R.sys.Emb T ↦ k (⟨x,hx⟩ : R.sys.pred Y)) key).trans dx

variable {W : Set G} (k : DeckProbe W)

include k

omit [S.Independent] in
theorem recover_in_hull
    (u v : T.Label X G) (hv : v.law = haarProb G) (he : f.range.HasLabel v.edge)
    (z : S.pred (X ⊗ₒ X))
    (hz : dist ((u.cross v).cell W) (f z) < rk ((u.cross v).cell W)) :
    (f.hullLabel u).HasLabel v := by
  let R := f.hullLabel u
  let e := f.toHullLabel u
  have ei : R.incl.comp e = f := f.incl_comp_toHullLabel u
  obtain ⟨p,hp⟩ := f.hasLabel_range.mp he
  change T.Splits X (f.label p) v at hp
  have hb := f.label_balanced.mp (hp.balanced hX hv)
  have hk : Locked R.incl v := k.locked_right R.incl v (f.hullLabel_has u).lift
    (z := e z) (by rw [Sub.HasLabel.incl_lift, ← Emb.comp_app, ei]; exact hz)
  simpa only [Emb.range_incl] using hk.descends eff (hb.emb e)
    (by rw [← Emb.comp_label, ei]; exact hp)

theorem anchor
    (m : Fin 3 → T.Label X G)
    (h : ∀ i, (m i).law = haarProb G)
    (he : ∀ i, f.range.HasLabel (m i).edge)
    (hd : ∀ g, ∃ d : T.Emb T, d.comp f = f ∧ ∀ i, d.label (m i) = (m i).shift g)
    (hz : ∀ i, i ≠ 0 → let x := ((m 0).cross (m i)).cell W; ∃ z, dist x (f z) < rk x) :
    f.range.HasLabel ((m 1).cross (m 2)) := by
  have hmem (i) (hi : i ≠ 0) : (f.hullLabel (m 0)).HasLabel (m i) :=
    let ⟨_,hx⟩ := hz i hi
    recover_in_hull eff f hX k _ _ (h i) (he i) _ hx
  intro D
  refine anchor_invariants eff f hX _ (h 0) (he 0) _
    ((hmem 1 (by decide)).cross (hmem 2 (by decide)) D) (fun g ↦ ?_)
  obtain ⟨d,df,dm⟩ := hd g
  refine ⟨d, df, dm 0, ?_⟩
  exact congrArg (·.cell D) (show d.label ((m 1).cross (m 2)) = _ by
    rw [Emb.label_cross, dm, dm, Meter.cross_shift])

end OAI.NumberTheory.Langlands.WireSys
