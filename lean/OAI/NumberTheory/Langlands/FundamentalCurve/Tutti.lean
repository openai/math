module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Accent

/-! Stamp. Combining support and desk checks (except masks and planting). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Sites Shadow Forms Standard Shape TopologicalSpace PrimeSpectrum

variable {k : Type} [Field k]
namespace Marks.Law
variable {D : Display k} {G : Ground} {M : Marks G.Pt D} (h : M.Law)
  (o : G.Retained)

include h

theorem nativeDen :
    Markings.nativeDen (fun i => M.patch (o.slot i)) = M.orders.denominators := by
  let m : Markings D := fun i => M.patch (o.slot i)
  have low {V} (g : m.Omission V) : ∃ K, V = M.patch K := by
    induction g with
    | one _ => exact ⟨_,rfl⟩
    | top => exact ⟨_,h.patch_bot.symm⟩
    | inf _ _ a b =>
      obtain ⟨K,rfl⟩ := a
      obtain ⟨L,rfl⟩ := b
      exact ⟨_,(h.patch_sup ..).symm⟩
  have high (K : Compacts G.Pt) :
      ∃ L, K ≤ L ∧ m.Omission (M.patch L) := by
    apply K.isCompact.induction_on
      (p := fun s => ∃ L : Compacts G.Pt, s ⊆ L ∧ m.Omission (M.patch L))
    · exact ⟨⊥,Set.empty_subset _,by rw [h.patch_bot]; exact .top⟩
    · rintro _ _ e ⟨L,u,r⟩
      exact ⟨_,e.trans u,r⟩
    · rintro _ _ ⟨L,u,r⟩ ⟨N,v,t⟩
      exact ⟨L ⊔ N, Set.union_subset_union u v,by rw [h.patch_sup]; exact r.inf t⟩

    · intro χ _
      obtain ⟨i,r⟩ := o.cover χ
      exact ⟨_,nhdsWithin_le_nhds ((o.open_slot i).mem_nhds r),o.slot i,
        Set.Subset.refl _, .one i⟩
  have eq (d e : Denominators D) (r : ∀ X, d.den X = e.den X) : d = e := by
    cases d; cases e; cases funext r; rfl
  apply eq
  intro X
  ext x
  change _ ↔ M.orders.Denom X x
  constructor
  · rintro ⟨_,g,u⟩
    obtain ⟨K,rfl⟩ := low g
    exact .basic (s := K) u
  · intro r
    induction r with
    | @basic _ K u =>
      obtain ⟨L,b,g⟩ := high K
      exact ⟨_,g,(h.patch_anti b X).trans u⟩
    | mul _ _ a b => exact (m.nativeDen.den X).mul_mem a b
    | dvd l _ a => exact m.nativeDen.saturated l a

end Marks.Law

namespace Game
variable {G : Ground} {A : Arena G}

theorem native_setup (g : Game G k) (s : Scores A g.R) (h : (g.single s).Law)
    (o : G.Retained) :
    (g.xMarks s o).native False = (g.xSetup s o).family :=
  congrArg (fun δ => (g.xMarks s o).approvals.family δ False) (h.nativeDen o)

end Game


namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws]

theorem key_permutation (o : L.ground.Retained) :
    ∃ e : Equiv.Perm ℕ, ∀ n, o.slot n = L.key (Shape.left.scale (e n)) := by
  choose x hx using o.nonempty
  let f := fun n => CompactPt.label (L := L) (x n)
  have eq (n) : o.slot n = L.key (f n) := by
    apply SetLike.coe_injective
    rw [o.eq_orbit (hx n)]
    exact Set.ext fun y => ((CompactPt.label_eq (x n) y).symm.trans eq_comm)
  have inj : Function.Injective f := fun i j h => o.inj (by rw [eq,eq,h])
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨q,rfl⟩ := CompactPt.label_surjective (L := L) v
    obtain ⟨i,h⟩ := o.cover q
    rw [eq] at h
    exact ⟨i,(show q.label = f i from h).symm⟩
  refine ⟨(Equiv.ofBijective f ⟨inj,surj⟩).trans Shape.left.scale.symm, fun n => ?_⟩
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact eq n

end Tower.Level


namespace Forms.Desk

variable (X : Desk k)

/-- The physical pack requirement. -/
def Chorded : Prop :=
  ∀ I, ∃ m : Mask X.R, X.d.Trusted m ∧
    ∀ (a : ℕ → X.R) (w : ℕ → ℝ) (C : ℝ),
      (∀ n, a n ∈ X.B.word I) → (∀ n, X.strict (a n)) →
      (∀ n, 1 ≤ w n) → (∀ n, X.s.height (X.act (a n)) ≤ C * w n) →
      m.Packs a w

/-- Support marker check. -/
def Prompt (M : Markings X.B.stack) : Prop :=
  ∀ i, ∃ (g : X.R) (p : X.G.Pt), (M i).on X.B.origin = basicOpen g ∧ IsUnit (X.act g) ∧
    0 < X.s.depth (X.A.inc p) (X.act g) ∧
    ∀ I x, x ∈ X.B.bg I → X.s.StrictAt (X.A.inc p) (x X.a)

variable {X} {M : Markings X.B.stack}

theorem Prompt.marked (h : X.Prompt M) (b : Prop) (e : X.d = (M.native b).dec X.B.origin)
    (c : X.Chorded) : X.Marked where
  pack := c
  backward r := by
    have pr := Markings.principal_of (M := M) (X := X.B.origin)
      (fun _ => ⟨Record.Chart.toChart _⟩) (fun i => by
        obtain ⟨g,_,k,_⟩ := h i
        exact ⟨_,k⟩)
    have k := (pr.exact b) (X.B.recordChart.step r)
    rw [X.B.recordChart.base_step] at k
    rw [e]
    exact k

  clocks := by
    rw [e]
    refine ⟨_, Or.inl (M.approvals.approvedBy M.nativeDen b X.B.origin), ?_⟩
    rintro _ ⟨m,rfl⟩ i
    obtain ⟨g,p,k,_,r⟩ := h i
    exact ⟨g,p,(m.compatible _ i).trans k.le,r⟩
  denom := by
    rw [e]
    exact Markings.den_unit (M := M) (X := X.B.origin) X.act (fun i => by
      obtain ⟨_,_,k,u,_⟩ := h i
      exact ⟨_,k,u⟩)

end Forms.Desk

namespace Tower
open Canvas
variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.score.Gates B.model]

theorem left_native [HaveComponent B.k] (o) :
    refrain T.prelude left = (T.high.game.xSetup T.high.score o).family := by
  have : Scores.Play T.high.game.model T.high.score := Level.CoreScores.play (L := T.high)
  have : Scores.Gates T.high.game.model T.high.score :=
    inferInstanceAs (Scores.Gates B.model T.high.score)
  obtain ⟨e,k⟩ := T.high.key_permutation o
  rw [← Game.native_setup _ _ T.high.operators.singleRules.single.toLaw]
  refine Markings.native_eq e ?_ False
  exact fun i => congrArg (T.high.game.single T.high.score).patch (k i).symm


variable [T.high.ExtraScores] [T.low.ExtraScores]
  [T.low.score.Gates B.model]

theorem zone_prompt (U : Deco.Family T.canvas.span.total) (key : T.ProperKey) (i) :
    (T.zones.desk U i).Prompt (partMarks T.prelude i) := by
  intro n
  cases i with
  | left =>
    obtain ⟨p,h⟩ := Level.CompactPt.label_surjective (L := T.high) (left.scale n)
    obtain ⟨g,e,a⟩ := T.sound_left (left.scale n)
    have hp : p ∈ T.high.key (left.scale n) := h
    exact ⟨g,p,e,a.unit,a.depth hp,
      fun _ _ hx => (T.high.operators.single_stage.bg_iff.mp hx).1.strictAt _⟩
  | mid S =>
    let q := S.enumerate n
    obtain ⟨p,h⟩ := Level.CompactPt.label_surjective (L := T.high) (some q.val)
    let x : (T.high.innerRegion S).ground.Pt := ⟨p,q.val,q.property,h⟩
    have hp : x ∈ T.midKey S (some q.val) := h
    obtain ⟨g,e,a⟩ := T.sound_mid S (some q.val) key
    exact ⟨g,x,e,a.unit,a.depth hp,
      fun _ _ hx => ((T.inner_unary S).bg_iff.mp hx).1.strictAt _⟩
  | right S =>
    let q := S.enumerate n
    obtain ⟨x,h⟩ := T.low.finite_has q.val
    have hp : x ∈ T.lowKey (some q.val) := T.low.over_finite.mp h
    obtain ⟨g,e,a⟩ := T.sound_right S (some q.val) key
    refine ⟨g,x,e,a.unit,a.depth hp, fun _ _ hx => ?_⟩
    have b := ((T.right.bg S.val _ _).mp hx).ok
    exact ⟨b.rat,b.retained q.property h⟩

variable [HaveComponent B.k] [T.high.Supply] [T.low.Supply] [B.model.Pencils]

theorem hymn_of (h : Matched T.prelude) (key : T.ProperKey)
    (pack : ∀ i, (T.zones.desk h.songbook i).Chorded)
    (hi : (T.high.score.meter B.k).Priced) (lo : (T.low.score.meter B.k).Priced)
    (plant : ∀ i, (T.zones.desk h.songbook i).Valid → (T.zones.desk h.songbook i).Planted) :
    T.Hymn h.songbook := by
  have mk (i) : (T.zones.desk h.songbook i).Marked :=
    (T.zone_prompt h.songbook key i).marked i.casing rfl (pack i)
  have st := zone_studio (T := T) h.songbook (fun k => k)
  have v (i) : (T.zones.desk h.songbook i).Valid := by
    refine (st i).valid (mk i) ?_
    cases i
    · exact hi
    · exact hi
    · exact lo
  exact {
    exact := h.song_exact (T.principals key)
    rightful := h.song_rightful (T.principals key)
    left := T.left_native
    middle := h.mid_song
    placed := ⟨v,fun i => (st i).equip (mk i) (plant i (v i))⟩ }

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
