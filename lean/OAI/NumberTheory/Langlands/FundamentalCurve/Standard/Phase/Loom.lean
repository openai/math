module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Tender
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Tune
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Landing
public import OAI.NumberTheory.Langlands.PointInterval

/-!
# Thread criteria for the sonata
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower ED
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

lemma reach_level [IntervalAPI] [ResolutionAPI false] (L : T.Level) :
    Reach L.wire := by
  intro p w s Y
  obtain ⟨U,X,Z,_,_,i,g,q,a,b⟩ :=
    (L.D.sub.horiz_valid false (by simp)).generates.interval_bundle Y.obj
  have x := (s (.of X) _ (.of Z) i g a (w U)).1
  exact (s (.of q.ker.obj) _ Y _ q ⟨q.ker.incl_monic, q.exact_ker,b⟩ x).2

variable (A : T.Atlas) (b : Beat)

abbrev Warp [Division] (M : T.Level) (f : Profile T.K) (j : T.high.H.AddMap M.H) :=
  SlotTransform T.high.D M.D.sub false false B.heightScalar j A.tape.mult
    (A.label.slots.slot 2 f).deg f

/-- Two layers of threads (major and minor) and maps between. -/
structure Loom (s : Stair T) where
  src : B.R.N → B.R.N
  j : T.high.H.AddMap T.low.H
  m : Set T.K → T.high.H.AddMap T.high.H
  post : AT (j.c.seq s.i.c) (m Set.univ).c
  res (e d) : AT (m e).c (m d).c
  lo (X : B.R.N) : Thread (T.low.horiz false).F (src X) (j.c (T.high.wire X).obj)
  hi (e) (X : B.R.N) : Thread (T.high.horiz false).F (src X) ((m e).c (T.high.wire X).obj)

namespace Loom

variable {s : Stair T} (k : Loom s)

def drum : CarrierDrum T s k.j where
  b := k.m
  r X e := k.post.app X.obj ≫ₐ (k.res Set.univ e).app X.obj

lemma natural {X Y : T.high.H.Bundle} (f : Mor X.obj Y.obj) (e) :
    Patch (s.i.c.map (k.j.c.map f)) ((k.m e).c.map f) (k.drum.r X e) (k.drum.r Y e) :=
  Patch.seq (k.post.natural f).symm ((k.res Set.univ e).natural f).symm

variable [Division] [B.R.TraceKit]

/-- Test a loom at a beat. -/
structure Play : Prop where
  major : Warp A T.low (b.bark Set.univ) k.j
  minor {e} : Thin e → Warp A T.high (b.bark e) (k.m e)
  epi X : (k.lo X).hom.Epic
  post X : Thread.Rows s.i.toBasedTMap (k.lo X) (k.hi Set.univ X)
    (k.post.app (T.high.wire X).obj)
  res {e d} : Thin e → Thin d → d ⊆ e → ∀ X, Thread.Sends (k.hi e X) (k.hi d X)
    ((k.res e d).app (T.high.wire X).obj)
  slide g {e} : Thin e → ∀ X, ∃ l, Thread.Rows (T.high.D.translate false (1,g))
    (k.hi e X) (k.hi ((· * g⁻¹) ⁻¹' e) X) l
  pause {q e} : Through q e → ∀ (x : T.high.CompactPt) {d}, 0 ≤ d →
    (b.brake q).fee (T.high.contact x) ≤ ENNReal.ofReal d →
    ∀ X, Thread.Pause (cool x d) (k.hi e X) (k.hi eᶜ X)

namespace Play
variable {k A b} (p : Play A b k)
include p
lemma row {e} (h : Thin e) X :
    Thread.Rows s.i.toBasedTMap (k.lo X) (k.hi e X) (k.drum.r (T.high.wire X) e) :=
  (p.post X).seq (p.res Thin.univ h (Set.subset_univ _) X)

lemma even (r : Reach T.high.wire) : k.drum.Even where
  natural {_ _} f {_} _ := (k.natural f _).symm
  rank X {e} h := by
    change T.high.H.rank ((k.m e).g X.gen) =
      _ * T.high.H.rank (s.i.g (k.j.g X.gen))
    rw [s.i.rank_eq,(p.minor h).rank,p.major.rank,b.whole,b.mass h.measurableSet]
    ring
  nested X {e d} h h' i := by
    use (k.res e d).app X.obj
    refine wire_ext r (via k.j s.i.toAddMap).map (fun f => (k.m d).c.map f) ?_ _ _
      (fun X Y f => (k.natural f e).seq ((k.res e d).natural f).symm)
      (fun X Y f => k.natural f d) ?_ X
    · intro _ _ _ _ _ t
      exact ⟨((k.m d).exactC t).monic, ((via k.j s.i.toAddMap).exactC t).epic⟩
    · intro x
      apply (s.i.exactC.map_epic (p.epi x)).cancel.mp
      exact ((p.row h x).seq (p.res h h' i x)).trans (p.row h' x).symm

lemma cover (v : k.drum.Valid) (g : T.K) {e} (h : Thin e) X :
    Flashed (s.reset g) k.drum e ((· * g⁻¹) ⁻¹' e) (T.high.wire X) :=
  test_filter _ (v _) (v _) h (h.slide _)
    (Thread.factor (s.reset g) (p.epi X) (p.row h X) (p.row (h.slide _) X) (p.slide _ h X))
    (Thread.factor (s.reset g) (p.epi X) (p.row h.compl X)
      (p.row (h.compl.slide _) X) (p.slide _ h.compl X))

lemma affordable [A.Valid] (c : b.Tender A) X : (k.drum.roll X).Affordable := by
  change Budget (fun e => T.high.H.deg ((k.m e).c X.obj))
  have m := A.tapeValid.mult_pos
  refine (((b.moment_budget.scale m.le).scale (abs_nonneg (T.high.H.deg X.obj))).add
    (c.budget.scale (T.high.H.rk_nonneg X.obj))).mode (fun e h => ?_)
  rw [(p.minor h).affine,mul_comm (_*_) _,mul_comm _ (T.high.H.rk _)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg m.le
    (Profile.moment_nonneg _))) _

end Play
end Loom

variable [Division] [B.R.TraceKit]
variable [SecondCountableTopology T.K]
    [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
    [T.high.Outlook] [T.high.ContactLaws]

lemma song [HeightAPI] [Means] [A.Valid] (h : T.HeightSetup) {s : Stair T}
    (r : Reach T.high.wire)
    (fin : ∀ b : Beat, ∀ q p, ∀ x : T.high.CompactPt, x.label = some p →
      T.high.contact x (b.band q) < ⊤)
    (l : ∀ b : Beat, b.t ≤ 1/50 → b.Tender A ∧ ∃ k : Loom s, Loom.Play A b k) :
    Sonata s := by
  refine ⟨1/50, by norm_num,fun b f => ?_⟩
  obtain ⟨c,k,p⟩ := l b f
  refine ⟨_,k.drum,⟨p.even r,p.affordable c,fun q => ?_,
    fun v g _ => p.cover v g⟩,fun pt =>
    ⟨p.major.horizontal pt.horizontal (by rw [b.whole]; exact b.pos),
      fun _ m => tune _ h (p.minor m) pt⟩⟩
  obtain ⟨_,n,t,m⟩ := b.hibernation (fin b q)
  exact ⟨_,n,t,fun e he _ x hx X =>
    (p.pause he x (n _) (m _ _ hx) X).stop (p.row he.thin X) (p.row he.compl.thin X)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
